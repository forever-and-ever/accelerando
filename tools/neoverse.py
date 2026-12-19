"""Replay the shared A64 trace against both calibrated cores."""

import re
from dataclasses import dataclass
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
MODELS = ("hot-v2", "hot-v1")
SUITES = ("fit", "order", "blind")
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
)


def model_id(index: int) -> str:
    return f"accelerando/aarch64/{CORES[index]}/{MODELS[index]}"


def clock_digest() -> str:
    files = [
        "ISA/AArch64/Execution",
        "Models/AArch64",
        "Models/Shared",
        "Models/Recent",
        "Models/Overlap",
        "Models/Neoverse",
    ]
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

    def cycles(self, index: int) -> int:
        return (self.cycles_v3, self.cycles_v2)[index]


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
    endpoints: tuple[int, int]
    prices: dict[str, Price]
    axioms: dict[str, list[str]]

    def receipt(self) -> dict[str, object]:
        p = self.prices[WITNESS]
        result = raid5_receipt(
            Platform(
                "aarch64",
                "Advanced SIMD",
                "AAPCS64 (little-endian)",
                "Accelerando.Raid5.Arm.Wide",
                "AArch64",
            ),
            self.region,
            p,
            [
                {
                    "id": model_id(i),
                    "clock_sha256": clock_digest(),
                    "lower": bound,
                    "upper": p.cycles(i),
                    "span": p.span,
                    "theorem": "Accelerando." + THEOREMS[i],
                }
                for i, bound in enumerate(self.endpoints)
            ],
            self.axioms,
            symbol=WITNESS,
        )
        result["assumptions"] = [
            "The projected decoder and execution rules match AArch64 for this slice.",
            "Every correct replacement admits replay within its charged input reads.",
            "On zero inputs with output initially 0xff, changed bytes are covered by charged writes.",
        ]
        return result

    def report(self, index: int) -> None:
        print(
            f"raid5  {len(self.region)} bytes  SHA-256 {sha256(self.region).hexdigest()}"
        )
        print(
            "Adaptive reads and output coverage on the hard input; full AArch64 refinement assumed"
        )
        print(f"{model_id(index)}  lower = upper = {self.endpoints[index]} cycles")


def certify(
    tmp: Path, path: Path | None = None, *, probes: bool = False
) -> Certificate:
    if path is None:
        path = tmp / "wide.o"
        run(
            [*BULK, "clang", "--target=aarch64-linux-gnu", "-c", WIDE, "-o", path],
            check=True,
        )
    image = Image.read(path, machine=183)
    region = body(image, WITNESS)
    if image.offset(WITNESS, WITNESS + "_end") != len(region):
        raise ValueError("rebuild256_end must immediately precede ret")
    regions = {WITNESS: region}
    if probes:
        for suite in SUITES:
            probe = Image.read(arm.assemble(tmp, probe=True, suite=suite), machine=183)
            for name in names(suite):
                raw = body(probe, name)
                if regions.setdefault(name, raw) != raw:
                    raise ValueError(f"{name}: linked controls differ between suites")
        if regions["pair256"] != region:
            raise ValueError("calibrated pair256 differs from the published witness")
    linked = tmp / "NeoverseLinked.lean"
    linked.write_text(
        (ROOT / "tools/NeoverseSeal.lean").read_text()
        + f"\nexample : Raid5.Arm.Wide.image = {list(region)} := by decide +kernel\n"
        + "".join(f"#eval score {list(b)}\n" for b in regions.values())
    )
    lines = lean(linked).splitlines()
    n = len(THEOREMS)
    axioms = check_axioms(lines[:n], THEOREMS)
    first, second = map(int, lines[n].split())
    prices = {
        key: Price(*map(int, line.split()))
        for key, line in zip(regions, lines[n + 1 :], strict=True)
    }
    if (prices[WITNESS].cycles_v3, prices[WITNESS].cycles_v2) != (first, second):
        raise ValueError("linked and certified costs differ")
    return Certificate(region, (first, second), prices, axioms)


def forecast(tmp: Path, cert: Certificate, suite: str) -> str:
    img = Image.read(tmp / suite, machine=183)
    lines = [
        f"cohort\t{arm.suite_id(suite)}",
        f"clock\t{clock_digest()}",
        "variant\tinstructions\treads\twrites\thits\tdepth\tspan\tservice_v3\tservice_v2\tcycles_v3\tcycles_v2\tsha256",
    ]
    for name in names(suite):
        p = cert.prices[name]
        digest = sha256(img.function(name)).hexdigest()
        lines.append(
            f"{name}\t{p.instructions}\t{p.reads}\t{p.writes}\t{p.hits}\t{p.depth}\t{p.span}\t"
            f"{p.service_v3}\t{p.service_v2}\t{p.cycles_v3}\t{p.cycles_v2}\t{digest}"
        )
    return "\n".join(lines) + "\n"
