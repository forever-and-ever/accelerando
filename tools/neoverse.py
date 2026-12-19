"""Replay the shared A64 trace against both calibrated cores."""

import json
import re
from dataclasses import dataclass
from enum import IntEnum
from hashlib import sha256
from pathlib import Path
from subprocess import run

import arm
from gate import (
    BULK,
    EVIDENCE,
    ROOT,
    Counts,
    Platform,
    check_axioms,
    lean,
    raid5_receipt,
)
from linked import Image

RECORD = EVIDENCE / "aarch64"
WITNESS = "rebuild256"
WIDE = arm.SOURCE.with_name("rebuild256.S")
CORES = ("neoverse-v3", "neoverse-v2")
SUITES = ("fit", "order", "blind", "address", "phase", "reserve", "pulse", "trial")


class Revision(IntEnum):
    SHARED = 0
    LOCALITY = 1
    RENDEZVOUS = 2

    def version(self, index: int) -> str:
        return f"hot-v{self + 2 - index}"

    @property
    def suites(self) -> tuple[str, ...]:
        return SUITES[: (3, 6, 8)[self]]

    @property
    def receipt(self) -> Path:
        return RECORD / ("raid5.json", "locality.json", "rendezvous.json")[self]

    @property
    def namespace(self) -> str:
        return "Accelerando.Raid5.Arm.Wide" + ("", ".Local", ".Join")[self]


LATEST = Revision.RENDEZVOUS
INTERVENTIONS = (
    "shared",
    "dispatch",
    "vector",
    "branch",
    "issue",
    "skew",
    "width",
    "address",
    "reuse",
    "overlap",
    "span",
    "groups",
)

THEOREMS = (
    "Raid5.Arm.Wide.optimalV3",
    "Raid5.Arm.Wide.optimalV2",
    "Raid5.Arm.Wide.correct",
    "Raid5.Arm.Wide.checked",
    "Raid5.Arm.Wide.hardRun",
    "Raid5.traffic_iff",
    "Shared.bound",
    "Recent.next",
    "overlap_le",
    "AArch64.lower_safe",
    "Validation.incompatible",
    "Raid5.Arm.Wide.Local.optimalV3",
    "Raid5.Arm.Wide.Local.optimalV2",
    "Raid5.Arm.Wide.hardTraffic",
    "AArch64.readKeys_length",
    "Recent.step",
    "Flow.Profile.blend_covers",
    "Neoverse.previous",
    "Raid5.Arm.Wide.Join.optimalV3",
    "Raid5.Arm.Wide.Join.optimalV2",
    "Flow.Profile.observed",
    "Neoverse.Locality.original",
    "Neoverse.Locality.covers",
    "Shared.optimal",
    "LeastWork.optimal",
    "LeastWork.bound",
    "AArch64.accessLog_eq",
    "Raid5.Arm.Wide.fullPairs",
    "Raid5.Arm.Wide.exactAccesses",
    "Raid5.Arm.Wide.allTariffs",
    "Raid5.perCall",
    "Raid5.Arm.Wide.leastEvery",
    "Raid5.Arm.Wide.everyFloor",
    "Raid5.Readback.correct",
    "Raid5.Readback.skip",
    "Raid5.Readback.warmPrice",
)


def model_id(index: int, revision: Revision) -> str:
    return f"accelerando/aarch64/{CORES[index]}/{revision.version(index)}"


def clock_digest(revision: Revision) -> str:
    files = [
        "ISA/AArch64/Execution",
        "Models/AArch64",
        "Models/Shared",
        "Models/Recent",
        "Models/Overlap",
        "Models/Neoverse",
    ]
    if revision >= Revision.LOCALITY:
        files.extend(["Models/Contention", "Models/Footprint", "Models/Counted"])
    if revision >= Revision.RENDEZVOUS:
        files.extend(["Models/Rendezvous", "Models/Indexed"])
    digest = sha256(bytes.fromhex(arm.clock_digest()))
    for stem in files:
        digest.update(
            sha256((ROOT / "Accelerando" / f"{stem}.lean").read_bytes()).digest()
        )
    return digest.hexdigest()


@dataclass(frozen=True, slots=True)
class Price(Counts):
    hits: int
    depth: int
    span: int
    service_v3: int
    service_v2: int
    cycles_v3: int
    cycles_v2: int
    immediate: int
    near: int
    aliases: int
    vectors: int
    locality_v3: int
    locality_v2: int

    narrow: int
    debt: int
    final_v3: int
    final_v2: int
    ablated: tuple[tuple[int, ...], tuple[int, ...]]
    axes: tuple[int, ...]

    @classmethod
    def parse(cls, line: str) -> Price:
        fields, v3, v2, axes = [tuple(map(int, col.split())) for col in line.split("|")]
        if len(v3) != 1 + len(INTERVENTIONS) or len(v2) != len(v3):
            raise ValueError("missing intervention columns")
        if fields[-2:] != (v3[0], v2[0]):
            raise ValueError("recomposed and certified prices differ")
        return cls(*fields, ablated=(v3[1:], v2[1:]), axes=axes)

    def cycles(self, index: int, revision: Revision) -> int:
        return (
            (self.cycles_v3, self.cycles_v2),
            (self.locality_v3, self.locality_v2),
            (self.final_v3, self.final_v2),
        )[revision][index]


def names(suite: str) -> list[str]:
    text = (
        (arm.LAB / f"{suite}.h")
        .read_text()
        .replace('#include "cases.h"', (arm.LAB / "cases.h").read_text().strip())
    )
    result = re.findall(r"^X\((\w+)\)$", text, re.MULTILINE)
    if (
        not result
        or len(result) != len(set(result))
        or len(result) != len(text.splitlines())
    ):
        raise ValueError(f"{suite}: invalid roster")
    return result


def body(image: Image, name: str) -> bytes:
    function = image.function(name)
    if not function.endswith(arm.RET):
        raise ValueError(f"{name}: missing ret")
    return function[:-4]


@dataclass(frozen=True, slots=True)
class Certificate:
    region: bytes
    endpoints: tuple[tuple[int, int], ...]
    prices: dict[str, Price]
    axioms: dict[str, list[str]]

    def receipt(self, revision: Revision) -> dict[str, object]:
        namespace = revision.namespace
        p = self.prices[WITNESS]
        result = raid5_receipt(
            Platform(
                "aarch64",
                "Advanced SIMD",
                "AAPCS64 (little-endian)",
                namespace,
                "AArch64",
            ),
            self.region,
            p,
            [
                {
                    "id": model_id(i, revision),
                    "clock_sha256": clock_digest(revision),
                    "lower": bound,
                    "upper": p.cycles(i, revision),
                    "span": p.span,
                    "theorem": f"{namespace}.optimalV{3 - i}",
                }
                for i, bound in enumerate(self.endpoints[revision])
            ],
            {
                key: value
                for key, value in self.axioms.items()
                if ".optimalV" not in key or key.startswith(namespace + ".optimalV")
            },
            symbol=WITNESS,
        )
        result["assumptions"] = [
            "The projected decoder and execution rules match AArch64 for this slice.",
            "Every correct replacement admits replay within its charged input reads.",
            "On zero inputs with output initially 0xff, changed bytes are covered by charged writes.",
        ]
        if revision == LATEST:
            result["traffic"] = {
                "width_bytes": 16,
                "every_call": "Accelerando.Raid5.Arm.Wide.leastEvery",
                "worst_case": "Accelerando.Raid5.Arm.Wide.allTariffs",
                "address_log": "Accelerando.Raid5.Arm.Wide.exactAccesses",
            }
        result["selection"] = (
            "Measured tie-break among equal-price schedules; not unique."
        )
        return result

    def report(self, index: int, revision: Revision) -> None:
        print(
            f"raid5  region  {len(self.region)} bytes  SHA-256 {sha256(self.region).hexdigest()}"
        )
        print(
            "Adaptive reads and output coverage on the hard input; full AArch64 refinement assumed"
        )
        print(
            f"{model_id(index, revision)}  lower = upper = {self.endpoints[revision][index]} cycles"
        )


def assemble(tmp: Path, source: Path = WIDE) -> Path:
    path = tmp / (source.stem + ".o")
    run(
        [*BULK, "clang", "--target=aarch64-linux-gnu", "-c", source, "-o", path],
        check=True,
    )
    return path


def certify(
    tmp: Path, path: Path | None = None, *, suites: tuple[str, ...] = ()
) -> Certificate:
    image = Image.read(path or assemble(tmp), machine=183)
    region = body(image, WITNESS)
    if image.offset(WITNESS, WITNESS + "_end") != len(region):
        raise ValueError("rebuild256_end must immediately precede ret")
    regions = {WITNESS: region}
    for suite in suites:
        probe = Image.read(arm.assemble(tmp, probe=True, suite=suite), machine=183)
        for name in names(suite):
            raw = body(probe, name)
            if regions.setdefault(name, raw) != raw:
                raise ValueError(f"{name}: linked controls differ between suites")
            if name == WITNESS and probe.offset(name, name + "_end") != len(raw):
                raise ValueError("misplaced witness boundary in probe")
    if "fit" in suites and regions["pair256"] != region:
        raise ValueError("calibrated pair256 differs from the published witness")
    linked = tmp / "NeoverseLinked.lean"
    linked.write_text(
        (ROOT / "tools/NeoverseSeal.lean").read_text()
        + f"\nexample : Raid5.Arm.Wide.image = {list(region)} := by decide +kernel\n"
        + "".join(f"#eval analyze {list(b)}\n" for b in regions.values())
    )
    lines = lean(linked).splitlines()
    n = len(THEOREMS)
    axioms = check_axioms(lines[:n], THEOREMS)
    numbers = iter(map(int, lines[n].split()))
    endpoints = tuple(zip(numbers, numbers, strict=True))
    prices = {
        key: Price.parse(line)
        for key, line in zip(regions, lines[n + 1 :], strict=True)
    }
    p = prices[WITNESS]
    if endpoints != tuple((p.cycles(0, r), p.cycles(1, r)) for r in Revision):
        raise ValueError("linked and certified costs differ")
    return Certificate(region, endpoints, prices, axioms)


def prediction_file(suite: str, revision: Revision) -> Path:
    base = next(r for r in Revision if suite in r.suites)
    suffix = "" if base == revision else f".{revision.name.lower()}"
    return RECORD / f"{suite}{suffix}.tsv"


def forecast(tmp: Path, cert: Certificate, suite: str, revision: Revision) -> str:
    img = Image.read(tmp / suite, machine=183)
    detail = (
        "service_v3\tservice_v2",
        "immediate\tnear\taliases\tvectors",
        "immediate\tnear\taliases\tvectors\tnarrow\tdebt",
    )[revision]
    lines = [
        f"cohort\t{arm.suite_id(suite)}",
        f"clock\t{clock_digest(revision)}",
        (
            "variant\tinstructions\treads\twrites\thits\tdepth\tspan\t"
            f"{detail}\tcycles_v3\tcycles_v2\tsha256"
        ),
    ]
    for name in names(suite):
        p = cert.prices[name]
        digest = sha256(img.function(name)).hexdigest()
        history = (p.immediate, p.near, p.aliases, p.vectors)
        details = (
            (p.service_v3, p.service_v2),
            history,
            (*history, p.narrow, p.debt),
        )[revision]
        fields = [
            name,
            p.instructions,
            p.reads,
            p.writes,
            p.hits,
            p.depth,
            p.span,
            *details,
            p.cycles(0, revision),
            p.cycles(1, revision),
            digest,
        ]
        lines.append("\t".join(map(str, fields)))
    return "\n".join(lines) + "\n"


def replay(tmp: Path, suites: tuple[str, ...] = SUITES) -> Certificate:
    cert = certify(tmp, suites=suites)
    for revision in Revision:
        if cert.receipt(revision) != json.loads(revision.receipt.read_text()):
            raise ValueError(f"{revision.receipt}: certificate mismatch")
        for suite in suites:
            if suite in revision.suites:
                frozen = prediction_file(suite, revision)
                if forecast(tmp, cert, suite, revision) != frozen.read_text():
                    raise ValueError(
                        f"{frozen}: linked bytes, clock or forecast changed"
                    )
    return cert
