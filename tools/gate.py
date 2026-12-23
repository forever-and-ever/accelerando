"""Bind the proof to the linked region. External decoders never supply proof terms."""

import re
import sys
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
from subprocess import check_output, run

from linked import Image
from lower import CLEANUP

ROOT = Path(__file__).resolve().parents[1]
TARGET = "accelerando/x86_64/zen2"
KERNEL = ROOT / "kernels/raid5"
CALIBRATION = ROOT / "calibration/raid5"
EVIDENCE = ROOT / "evidence"
LAUNCHER = Path.home() / ".local/libexec/cpu-lanes"
BULK = [LAUNCHER] if LAUNCHER.is_file() else []
THEOREMS = (
    "Raid5.optimalV1",
    "Raid5.optimalV2",
    "Raid5.optimalV3",
    "Raid5.optimalV4",
    "Raid5.outputV1",
    "Raid5.outputV2",
    "Raid5.outputV3",
    "Raid5.outputV4",
    "Raid5.adaptive",
    "Raid5.portable",
    "Zen2.Pipeline.hotV2",
    "Zen2.Pipeline.hotV3",
    "Zen2.Pipeline.hotV4",
    "Window.fifo",
    "Pending.blocked",
    "Validation.collision",
    "Validation.feasible_iff",
    "Validation.incompatible",
    "Certified.excludes",
    "Certified.addConstraint",
)
STANDARD = {"propext", "Quot.sound", "Classical.choice"}
EXHIBITS = ("Accelerando.Schedule.Examples", "Accelerando.Schedule.Prophecy")


def build(*targets: str) -> None:
    if "Historical" in targets:
        targets += EXHIBITS
    run(
        ["lake", "build", "Accelerando", *targets],
        cwd=ROOT,
        check=True,
        stdout=sys.stderr,
    )

    if "Historical" in targets:
        run(
            ["lake", "env", "leanchecker", "--fresh", "Accelerando"],
            cwd=ROOT,
            check=True,
        )


def lean(*args: str | Path) -> str:
    return check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false", *args],
        text=True,
        cwd=ROOT,
    )


def assemble(tmp: Path, cases: list[str] | None = None) -> Path:
    program = tmp / ("probe" if cases else "rebuild.o")
    command: list[Path | str] = [
        *BULK,
        "gcc",
        "-Wa,--fatal-warnings",
        "-Werror",
        "-Wall",
        "-Wextra",
        "-O3",
    ]
    if cases:
        if not all(re.fullmatch(r"[a-z][a-z_0-9]*", c) for c in cases):
            raise ValueError("invalid kernel symbol")
        (tmp / "cases.h").write_text("".join(f"X({c})\n" for c in cases))
        command.extend(["-I", tmp, "-I", KERNEL, CALIBRATION / "probe.c"])
    else:
        command.append("-c")
    command.append(KERNEL / "rebuild.S")
    if cases:
        command.append(CALIBRATION / "controls.S")
    run([*command, "-o", program], check=True)
    return program


@dataclass(frozen=True, slots=True)
class Counts:
    instructions: int
    reads: int
    writes: int


@dataclass(frozen=True, slots=True)
class Platform:
    isa: str
    extension: str
    abi: str
    namespace: str
    slice_name: str


def raid5_receipt(
    platform: Platform,
    region: bytes,
    counts: Counts,
    models: list[dict[str, object]],
    axioms: dict[str, list[str]],
    *,
    symbol: str = "rebuild",
) -> dict[str, object]:
    return {
        "format": "accelerando/v1",
        "result": "raid5",
        "isa": platform.isa,
        "extensions": [platform.extension],
        "abi": platform.abi,
        "region": {
            "start": symbol,
            "end": symbol + "_end",
            "bytes": len(region),
            "sha256": sha256(region).hexdigest(),
        },
        "specification": "Accelerando.Raid5.answer",
        "contract_sha256": sha256((ROOT / "semantics.md").read_bytes()).hexdigest(),
        "implementation": f"{platform.namespace}.Realizes",
        "competitors": f"{platform.namespace}.Eligible",
        "assumptions": [
            f"The projected decoder and execution rules match {platform.slice_name} for this slice.",
            "Every legal replacement admits replay within its charged input reads.",
        ],
        "instructions": counts.instructions,
        "reads": counts.reads,
        "writes": counts.writes,
        "models": models,
        "axioms": axioms,
        "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
    }


@dataclass(frozen=True, slots=True)
class Prices(Counts):
    v1: int
    span1: int
    v2: int
    span2: int
    v3: int
    span3: int
    v4: int
    span4: int

    @property
    def clocks(self) -> tuple[tuple[int, int], ...]:
        return (
            (self.v1, self.span1),
            (self.v2, self.span2),
            (self.v3, self.span3),
            (self.v4, self.span4),
        )


def check_axioms(
    lines: list[str], theorems: tuple[str, ...] = THEOREMS
) -> dict[str, list[str]]:
    result: dict[str, list[str]] = {}
    for short, line in zip(theorems, lines, strict=True):
        name = "Accelerando." + short
        head = f"'{name}' depends on axioms: ["
        if line == f"'{name}' does not depend on any axioms":
            result[name] = []
        elif line.startswith(head) and line.endswith("]"):
            axioms = line[len(head) : -1].split(", ")
            if set(axioms) - STANDARD:
                raise ValueError(f"unapproved axiom: {line}")
            result[name] = axioms
        else:
            raise ValueError(f"expected axiom report for {name}, got {line}")
    return result


def check_laws(tmp: Path) -> None:
    facts = (
        "ABI.lift",
        "ABI.returning",
        "Joint.Examples.fanout",
        "Joint.Examples.integral",
        "Joint.Examples.recurrence",
        "Joint.Prophecy.offline",
        "Joint.Prophecy.blind",
        "Joint.Prophecy.online",
        "ISA.traced",
        "ISA.Path.unique",
        "ProfileOptimal.excludes",
        "ReadWindow.separate",
        "Scan.FirstAt.basis",
        "Scan.Region.certify",
        "X86.Block.maskedPrefix",
        "Scan.Sweep.length",
        "Basis.pair_length",
        "Experiment.replay_iff",
        "Implements.agree",
        "Implements.seq",
        "Raid5.Placed.disjoint",
        "Raid5.Spill.Arm.charged",
        "Raid5.Spill.Zen.charged",
        "Sad.Neon.decoded",
        "Sad.Neon.accesses",
        "Sad.optimal",
        "Sad.Neon.simulates",
        "Simulates.transport",
        "Scan.asciiOptimal",
        "Scan.jsonOptimal",
        "Store.Machine.Returns.written",
        "Store.Port.replay",
        "Store.Port.covered",
        "Json.within",
        "Json.shortGap",
        "WorstCertified.excludes",
        "WorstCertified.competitive",
        "WorstCertified.lex_iff",
        "WorstCertified.strengthen",
        "Certified.competitive",
        "Certified.lex_iff",
        "FanIn.Circuit.feasible",
        "FanIn.Feasible.bound",
        "FanIn.binary_iff",
        "FanIn.ternary_iff",
        "Neoverse.Rendezvous.shared_inputs",
        "Neoverse.Rendezvous.tariff_price",
        "NoMore.extend",
        "NoMore.iff_all",
        "NoMore.optimal",
        "Tariff.blend_price",
        "Tariff.pipeline_price",
        "Validation.Ranked.ofFits",
        "Validation.clean_iff",
        "Validation.rankable_iff",
        "Validation.monotone_iff",
        "Validation.repair_iff",
        "Validation.worst_spec",
        "Zen2.Pipeline.tariff_price",
        "frontier.covers",
        "mem_minima",
        "mem_prioritize",
    )
    source = tmp / "Laws.lean"
    source.write_text(
        "import Accelerando\n"
        + "".join(f"import {module}\n" for module in EXHIBITS)
        + "".join(f"#print axioms Accelerando.{fact}\n" for fact in facts)
    )
    check_axioms(lean(source).splitlines(), facts)


def clock_digest(version: int) -> str:
    lean = ROOT / "Accelerando"
    files = [
        ROOT / "lean-toolchain",
        lean / "Core/Capacity.lean",
        lean / "Models/Trace.lean",
        lean / "Models/Pressure.lean",
        lean / "Models/Span.lean",
        *(
            lean / f"Models/Zen2/HotV{i}.lean"
            for i in range(min(version, 2), version + 1)
        ),
    ]
    return sha256(
        b"".join(sha256(file.read_bytes()).digest() for file in files)
    ).hexdigest()


@dataclass(frozen=True, slots=True)
class Seal:
    region: bytes
    prices: Prices
    write_floors: tuple[int, int, int, int]
    axioms: dict[str, list[str]]

    def receipt(self) -> dict[str, object]:
        p = self.prices
        return raid5_receipt(
            Platform("x86_64", "AVX2", "System V AMD64", "Accelerando.Raid5", "x86-64"),
            self.region,
            p,
            [
                {
                    "id": f"{TARGET}/hot-v{i}",
                    "clock_sha256": clock_digest(i),
                    "lower": price,
                    "worst_case_write_bound": self.write_floors[i - 1],
                    "upper": price,
                    "span": span,
                    "theorem": f"Accelerando.Raid5.optimalV{i}",
                }
                for i, (price, span) in enumerate(p.clocks, 1)
            ],
            self.axioms,
        )


def certify(tmp: Path, image: Image) -> Seal:
    body = image.function("rebuild")
    end = image.offset("rebuild", "rebuild_end")
    if body[end:] != CLEANUP:
        raise ValueError("expected vzeroupper and ret after rebuild_end")
    region = body[:end]
    source = (ROOT / "tools/Seal.lean").read_text()
    seal = tmp / "Linked.lean"
    seal.write_text(source + f"\nexample : Raid5.image = {list(region)} := by rfl\n")
    *lines, row = lean(seal).splitlines()
    *stats, w1, w2, w3, w4 = map(int, row.split())
    return Seal(region, Prices(*stats), (w1, w2, w3, w4), check_axioms(lines))
