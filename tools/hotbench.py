"""Cross every line phase with every arm, including the selector's losing paths."""

import json
from dataclasses import dataclass
from pathlib import Path
from subprocess import run

import dense
import maskbench as bench
from arm import PROBE_FLAGS
from callers import Batch, Body, direct
from clockwork import digest
from gate import BULK, EVIDENCE, ROOT
from linked import Image

LAB = ROOT / "calibration/hot"
DATA = EVIDENCE / "hot"
COHORT = DATA / "cohort.json"
FORECAST = DATA / "forecast.json"
COMPILER = LAB / "clang23.tsv"
PHASES = {f"p{i}": (0, i // 2 * 64, i % 2 * 64) for i in range(4)}
HELD = {
    f"swap{i}": (64, a ^ 64, b ^ 64) for i, (_, a, b) in enumerate(PHASES.values())
} | {
    "off16": (16, 80, 32),
    "off32": (32, 96, 48),
    "off48": (48, 16, 112),
    "off96": (96, 0, 112),
}
LAYOUTS = PHASES | HELD | {"shuffle": (0, 0, 0)}
CONTROLS = (*bench.CONTROL, "columns")
ARMS = tuple(f"arm{i}" for i in range(4))
METHODS = ("hot", "skip", *ARMS, *CONTROLS)
CALLS = 16384


def translation(path: Path) -> str:
    image = Image.read(path, machine=183)
    return "".join(
        f"columns_{op}\t{image.function('columns_' + op).hex()}\n" for op in dense.OPS
    )


def leaf(code: bytes, i: int) -> bytes:
    start = 76 + 384 * i
    return code[start : start + 348]


@dataclass(frozen=True, slots=True)
class Selector(Body):
    skip: bool = False

    @property
    def retired(self) -> int:
        arms = {Body(self.name, leaf(self.code, i), 16).retired for i in range(4)}
        if arms != {1362}:
            raise ValueError(f"{self.name}: unequal arm lengths")
        return arms.pop() + (5 if self.skip else 7)


def bypass(code: bytes) -> bytes:
    shifted = bytearray(code)
    for index, arm in ((4, 1), (6, 3), (7, 0), (8, 2)):
        pos = index * 4
        branch = 0x14000000 + 17 + 96 * arm - index
        if code[pos : pos + 4] != branch.to_bytes(4, "little"):
            raise ValueError("unexpected landing")
        shifted[pos : pos + 4] = (branch + 2).to_bytes(4, "little")
    return bytes(shifted)


def roster(seal: dense.Seal) -> dict[str, Body]:
    bodies = bench.controls()
    for row in COMPILER.read_text().splitlines():
        name, hexcode = row.split("\t")
        bodies.append(Body(name, bytes.fromhex(hexcode), 16))
    for op in dense.OPS:
        name = dense.hot_symbol(op)
        code = bytes.fromhex(seal.result["symbols"][name]["hex"])
        bodies.extend(
            [
                Selector(name, code),
                Selector(f"skip_{op}", bypass(code), skip=True),
            ]
        )
        bodies.extend(
            Body(f"{method}_{op}", leaf(code, i), 16) for i, method in enumerate(ARMS)
        )
    return {b.name: b for b in bodies}


@dataclass(frozen=True, slots=True)
class Case:
    layout: str
    op: str
    method: str

    @property
    def symbol(self) -> str:
        return (
            dense.hot_symbol(self.op)
            if self.method == "hot"
            else f"{self.method}_{self.op}"
        )

    @property
    def name(self) -> str:
        return f"{self.layout}_{self.op}_{self.method}"

    @property
    def loop(self) -> str:
        return ("mix_" if self.layout == "shuffle" else "call_0_") + self.symbol

    def cell(self) -> str:
        d, a, b = LAYOUTS[self.layout]
        ours = int(self.method not in CONTROLS)
        return (
            f"CELL({self.name},{self.loop},{bench.OPERATION[self.op]},{ours},"
            f"{d},{a},{b},{CALLS},1,1,0)\n"
        )


def suite() -> list[Case]:
    return [
        Case(layout, op, method)
        for layout in LAYOUTS
        for op in dense.OPS
        if layout not in HELD or op == "xor"
        for method in METHODS
    ]


def batches(bodies: dict[str, Body]) -> list[Batch]:
    return [
        Batch(
            c.name,
            CALLS,
            bodies[c.symbol].retired + (12 if c.layout == "shuffle" else 6),
        )
        for c in suite()
    ]


def build(tmp: Path, exe: Path, bodies: dict[str, Body]) -> None:
    (tmp / "functions.inc").write_text("".join(f"caller {n},0\n" for n in bodies))
    (tmp / "shuffle.inc").write_text("".join(f"shuffle {n}\n" for n in bodies))
    (tmp / "cases.h").write_text("".join(c.cell() for c in suite()))
    comparisons = tmp / "variants.S"
    comparisons.write_text(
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
            bench.MONITOR,
            "-I",
            dense.SOURCE,
            f"-DSAMPLE_COUNT={len(suite())}",
            bench.LAB / "driver.c",
            bench.LAB / "caller.S",
            LAB / "shuffle.S",
            comparisons,
            dense.SOURCE / "hot.S",
            "-o",
            exe,
        ],
        check=True,
    )


def identity(exe: Path, bodies: dict[str, Body]) -> dict[str, object]:
    links = direct(
        exe,
        bodies.values(),
        (
            ("shuffle" if c.layout == "shuffle" else "fixed", c.loop, c.symbol)
            for c in suite()
        ),
    )
    image = Image.read(exe, machine=183)
    for name in bodies:
        if (image.vma + image.symbols[name]) % 64:
            raise ValueError(f"{name}: entry is not line aligned")
    inputs = [
        LAB / "columns.c",
        COMPILER,
        LAB / "shuffle.S",
        bench.LAB / "control.c",
        bench.COMPILER,
        bench.LAB / "caller.S",
        bench.LAB / "driver.c",
        bench.MONITOR / "counters.h",
        dense.SOURCE / "hot.S",
        dense.SOURCE / "mask.h",
        dense.SOURCE / "size.h",
    ]
    return {
        "compiler": "Clang 23.1.7 (-O3 -mcpu=neoverse-v3)",
        "inputs": {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in inputs},
        "functions": {name: b.summary() for name, b in bodies.items()},
        "callers": links,
        "offsets": {key: list(pos) for key, pos in LAYOUTS.items()},
        "cases": digest("".join(c.cell() for c in suite()).encode()),
    }


def worker(tmp: Path, seal: dense.Seal) -> Path:
    body = roster(seal)
    exe = tmp / "worker-hot"
    build(tmp, exe, body)
    if identity(exe, body) != json.loads(COHORT.read_text()):
        raise ValueError("selector, caller or trial design changed")
    return exe


def certify(tmp: Path, path: Path | None = None) -> dense.Seal:
    checked = dense.hot(tmp, path)
    if checked.summary() != json.loads(FORECAST.read_text()):
        raise ValueError("selector certificate changed")
    return checked
