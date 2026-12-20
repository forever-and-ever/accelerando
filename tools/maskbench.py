"""One Linux AArch64 caller, frozen compiler controls and diagnostic cohorts."""

import json
from dataclasses import dataclass
from pathlib import Path
from struct import iter_unpack
from subprocess import run

import dense
from arm import PROBE_FLAGS
from clockwork import digest
from gate import BULK, ROOT
from linked import Image

LAB = ROOT / "calibration/dense"
MONITOR = ROOT / "calibration/schedule"
COMPILER = LAB / "clang23.tsv"
COHORT = dense.DATA / "cohort.json"
CONTROL = {"plain": 128, "words": 128, "by8": 64, "by16": 32, "twice": 16}
OPERATION = {
    "and": "intersect",
    "or": "unite",
    "xor": "difference",
    "andnot": "subtract",
}
# Byte offsets in destination, left, right order.
LAYOUTS = {
    "page": (0, 0, 0),
    "skew": (0, 32, 64),
    "half": (64, 0, 0),
    "odd": (0, 16, 48),
    "rotate": (32, 64, 96),
    "shared": (0, 64, 64),
    "cross": (16, 0, 0),
    "shift": (48, 16, 32),
}
METHODS = ("mask", *CONTROL)


@dataclass(frozen=True, slots=True)
class Body:
    name: str
    code: bytes
    trips: int

    @property
    def retired(self) -> int:
        """One back edge and no tail path. Count the actual linked instructions."""
        words = [w for (w,) in iter_unpack("<I", self.code)]
        offsets = [
            (w >> 5 & 0x7FFFF) - 0x80000 for w in words if w & 0xFF00001F == 0x54000001
        ]
        if (
            len(offsets) != 1
            or not -len(words) < offsets[0] < 0
            or words[-1] != 0xD65F03C0
        ):
            raise ValueError(f"{self.name}: expected one counted B.NE and RET")
        return len(words) + (1 - offsets[0]) * (self.trips - 1)

    def assembly(self) -> str:
        lines = [
            ".p2align 6",
            f".global {self.name}",
            f".type {self.name},%function",
            f"{self.name}:",
        ]
        lines.extend(f".inst {w:#x}" for (w,) in iter_unpack("<I", self.code))
        lines.append(f".size {self.name},.-{self.name}")
        return "\n".join(lines) + "\n"


def translation(path: Path) -> str:
    """Record a particular compiler's machine code, not whatever runs on the verifier."""
    image = Image.read(path, machine=183)
    return "".join(
        f"{method}_{op}\t{image.function(method + '_' + op).hex()}\n"
        for op in dense.OPS
        for method in CONTROL
    )


def controls() -> list[Body]:
    code = dict(line.split("\t") for line in COMPILER.read_text().splitlines())
    result = []
    for op in dense.OPS:
        for method, trips in CONTROL.items():
            name = f"{method}_{op}"
            result.append(Body(name, bytes.fromhex(code[name]), trips))
    return result


@dataclass(frozen=True, slots=True)
class Case:
    layout: str
    op: str
    method: str
    calls: int
    span: int = 1
    burst: int = 1
    alias: int = 0

    @property
    def name(self) -> str:
        return f"{self.layout}_{self.op}_{self.method}"

    @property
    def symbol(self) -> str:
        return (
            dense.symbol(self.op)
            if self.method == "mask"
            else f"{self.method}_{self.op}"
        )

    @property
    def loop(self) -> str:
        return f"call_{int(self.span > 1)}_{self.symbol}"

    @property
    def overhead(self) -> int:
        return 8 if self.span > 1 else 6

    def cell(self) -> str:
        d, a, b = LAYOUTS.get(self.layout, (0, 0, 0))
        return (
            f"CELL({self.name},{self.loop},{OPERATION[self.op]},{int(self.method == 'mask')},"
            f"{d},{a},{b},{self.calls},{self.span},{self.burst},{self.alias})\n"
        )


def trials() -> list[Case]:
    hot = [Case(l, op, m, 16384) for l in LAYOUTS for op in dense.OPS for m in METHODS]
    sweep = [Case(f"span{n}", "xor", m, 8192, n) for n in (16, 8192) for m in METHODS]
    wave = [Case("pulse", "xor", m, 128, burst=128) for m in ("mask", "plain", "twice")]
    alias = [
        Case(f"inplace{k}", op, "mask", 16384, alias=k)
        for k in (1, 2, 3)
        for op in dense.OPS
    ]
    return hot + sweep + wave + alias


def build(tmp: Path, exe: Path) -> None:
    suite = trials()
    wrappers = dict.fromkeys(f"caller {c.symbol},{int(c.span > 1)}\n" for c in suite)
    (tmp / "functions.inc").write_text("".join(wrappers))
    (tmp / "cases.h").write_text("".join(c.cell() for c in suite))
    frozen = tmp / "controls.S"
    frozen.write_text(".text\n" + "".join(fn.assembly() for fn in controls()))
    run(
        [
            *BULK,
            "clang",
            *PROBE_FLAGS,
            "-I",
            tmp,
            "-I",
            MONITOR,
            "-I",
            dense.SOURCE,
            f"-DSAMPLE_COUNT={sum(c.burst for c in suite)}",
            LAB / "driver.c",
            LAB / "caller.S",
            frozen,
            dense.SOURCE / "mask.S",
            "-o",
            exe,
        ],
        check=True,
    )


def roster(seal: dense.Seal) -> dict[str, Body]:
    compiled = controls()
    implementations = [
        Body(name, bytes.fromhex(info["hex"]), 16)
        for name, info in seal.result["symbols"].items()
    ]
    return {fn.name: fn for fn in compiled + implementations}


def identity(seal: dense.Seal, callers: dict[str, str]) -> dict[str, object]:
    inputs = [
        LAB / "control.c",
        COMPILER,
        LAB / "caller.S",
        LAB / "driver.c",
        MONITOR / "counters.h",
        dense.SOURCE / "size.h",
        dense.SOURCE / "mask.h",
        dense.SOURCE / "mask.S",
    ]
    return {
        "callers": callers,
        "compiler": "Clang 23.1.7 (-O3 -mcpu=neoverse-v3)",
        "inputs": {
            str(path.relative_to(ROOT)): digest(path.read_bytes()) for path in inputs
        },
        "functions": {
            name: {"bytes": len(b.code), "retired": b.retired, "sha256": digest(b.code)}
            for name, b in roster(seal).items()
        },
        "offsets": {key: list(pos) for key, pos in LAYOUTS.items()},
        "cases": digest("".join(c.cell() for c in trials()).encode()),
    }


def check_link(seal: dense.Seal, exe: Path) -> dict[str, str]:
    image = Image.read(exe, machine=183)
    for fn in roster(seal).values():
        if image.function(fn.name) != fn.code:
            raise ValueError(
                f"{fn.name}: measurement body differs from certificate or control"
            )
    callers = {}
    for c in trials():
        code = bytearray(image.function(c.loop))
        start = image.symbols[c.loop]
        target = image.symbols[c.symbol]
        calls = []
        for i, (word,) in enumerate(iter_unpack("<I", code)):
            if word >> 26 == 0b100101:
                displacement = word & 0x3FFFFFF
                if displacement >= 0x2000000:
                    displacement -= 0x4000000
                calls.append(start + 4 * (i + displacement))
                code[4 * i : 4 * i + 4] = (0x94000000).to_bytes(4, "little")
        if calls != [target]:
            raise ValueError(f"{c.name}: wrong direct-call target")
        kind = "stream" if c.span > 1 else "hot"
        if callers.setdefault(kind, code.hex()) != code.hex():
            raise ValueError(f"{c.name}: caller body differs within cohort")
    return callers


def worker(tmp: Path, seal: dense.Seal) -> Path:
    exe = tmp / "worker-mask"
    build(tmp, exe)
    if identity(seal, check_link(seal, exe)) != json.loads(COHORT.read_text()):
        raise ValueError("dense caller or measurements differ from the frozen cohort")
    return exe
