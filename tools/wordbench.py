"""Follow a ring with the actual value returned by each linked function."""

import json
from dataclasses import dataclass
from pathlib import Path
from subprocess import run

from arm import PROBE_FLAGS
from callers import Batch, Body, direct
from clockwork import digest
from gate import BULK, EVIDENCE, ROOT
from linked import Image

LAB = ROOT / "calibration/fold"
MONITOR = ROOT / "calibration/schedule"
DATA = EVIDENCE / "fold"
COMPILER = LAB / "clang23.tsv"
SOURCE = ROOT / "kernels/fold/words.S"
OPS = ("sum", "xor")
SIZES = (8, 12, 16)
CONTROLS = ("plain", "scalar")
METHODS = ("accelerando", *CONTROLS, "pair", "split")
CALLS = 1 << 17


def compiler(
    tmp: Path, source: Path = LAB / "control.c", sizes: tuple[int, ...] = SIZES
) -> str:
    lines = []
    for tag in CONTROLS:
        obj = tmp / "controls.o"
        flags = [] if tag == "plain" else ["-fno-vectorize", "-fno-slp-vectorize"]
        run(
            [
                *BULK,
                "clang",
                "--target=aarch64-linux-gnu",
                "-mcpu=neoverse-v3",
                "-O3",
                "-ffreestanding",
                "-fno-builtin",
                "-fno-stack-protector",
                "-nostdlib",
                *flags,
                "-c",
                source,
                "-o",
                obj,
            ],
            check=True,
        )
        image = Image.read(obj, machine=183)
        for op in OPS:
            for n in sizes:
                name = f"{op}{n}"
                lines.append(f"{tag}_{name}\t{image.function(name).hex()}\n")
    return "".join(lines)


def controls(path: Path = COMPILER) -> dict[str, Body]:
    return {
        name: Body(name, bytes.fromhex(code))
        for name, code in (row.split("\t") for row in path.read_text().splitlines())
    }


@dataclass(frozen=True, slots=True)
class Case:
    op: str
    words: int
    offset: int
    independent: bool
    method: str

    @property
    def symbol(self) -> str:
        return f"{self.method}_{self.op}{self.words}"

    @property
    def caller(self) -> str:
        return f"call_{int(self.independent)}_{self.symbol}"

    @property
    def name(self) -> str:
        kind = "free" if self.independent else "ring"
        return f"{kind}{self.offset}_{self.symbol}"

    def cell(self) -> str:
        return (
            f"CELL({self.name},{self.caller},{int(self.op == 'xor')},"
            f"{self.words},{self.offset // 8},{int(self.independent)},{CALLS})\n"
        )


def suite() -> list[Case]:
    return [
        Case(op, n, offset, independent, method)
        for independent in (False, True)
        for offset in range(0, 64 if independent else 72, 8)
        for op in OPS
        for n in SIZES
        for method in METHODS
    ]


def retired(c: Case, body: Body) -> int:
    if c.method in ("accelerando", "accelerando_rake", "accelerando_brace"):
        # One TBNZ and one 7-instruction group per four words, RET included.
        return 1 + 7 * (c.words // 4)
    return body.retired


def batches(bodies: dict[str, Body], cells: list[Case] | None = None) -> list[Batch]:
    return [
        Batch(c.name, CALLS, retired(c, bodies[c.symbol]) + 3 + int(c.independent))
        for c in (suite() if cells is None else cells)
    ]


def build(
    tmp: Path,
    exe: Path,
    bodies: dict[str, Body],
    *,
    cells: list[Case] | None = None,
    source: Path = SOURCE,
    extra: tuple[Path, ...] = (),
) -> None:
    (tmp / "functions.inc").write_text(
        "".join(f"caller {n},0\ncaller {n},1\n" for n in bodies)
    )
    (tmp / "cases.h").write_text(
        "".join(c.cell() for c in (suite() if cells is None else cells))
    )
    variants = tmp / "controls.S"
    variants.write_text(
        ".text\n"
        + "".join(
            b.assembly()
            for name, b in bodies.items()
            if not name.startswith("accelerando_")
        )
    )
    run(
        [
            *BULK,
            "clang",
            *PROBE_FLAGS,
            "-I",
            tmp,
            "-I",
            MONITOR,
            LAB / "driver.c",
            LAB / "caller.S",
            variants,
            source,
            *extra,
            "-o",
            exe,
        ],
        check=True,
    )


def identity(
    exe: Path, bodies: dict[str, Body], *, cells: list[Case] | None = None
) -> dict[str, object]:
    generated = cells is not None
    if cells is None:
        cells = suite()
    links = direct(
        exe,
        bodies.values(),
        ((str(int(c.independent)), c.caller, c.symbol) for c in cells if c.offset == 0),
    )
    image = Image.read(exe, machine=183)
    for name in bodies:
        if (image.vma + image.symbols[name]) % 64:
            raise ValueError(f"{name}: entry is not line aligned")
    inputs = [
        LAB / "caller.S",
        LAB / "driver.c",
        MONITOR / "counters.h",
        MONITOR / "trials.h",
    ]
    extra = {}
    if not generated:
        inputs.extend([LAB / "control.c", LAB / "pairs.S", COMPILER, SOURCE])
        extra["compiler"] = "Clang 23.1.7 (-O3 -mcpu=neoverse-v3)"
    return {
        **extra,
        "inputs": {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in inputs},
        "functions": {
            c.symbol: {
                "bytes": len(bodies[c.symbol].code),
                "sha256": digest(bodies[c.symbol].code),
                "retired": retired(c, bodies[c.symbol]),
            }
            for c in cells
            if c.offset == 0 and not c.independent
        },
        "callers": links,
        "cases": digest("".join(c.cell() for c in cells).encode()),
    }


def worker(tmp: Path, bodies: dict[str, Body]) -> Path:
    exe = tmp / "word-worker"
    build(tmp, exe, bodies)
    if identity(exe, bodies) != json.loads((DATA / "cohort.json").read_text()):
        raise ValueError("word reduction cohort changed")
    return exe
