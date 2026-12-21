"""A blind line-crossing test and mixed-width store search on Graviton3."""

import json
from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path
from subprocess import run

import crucible
import forge
import portbench
import transfer
from arm import PROBE_FLAGS
from clockwork import digest, executable
from gate import BULK, ROOT

LOCK = transfer.DATA / "breach.json"
CALLS = 8192
SOURCES = (
    transfer.HERE / "breach.c",
    forge.HERE / "relay.S",
    forge.SHARED / "trials.h",
    forge.SHARED / "counters.h",
    crucible.SOURCE,
    portbench.SOURCE,
)


@dataclass(frozen=True, slots=True)
class Routine:
    name: str
    insns: int
    source: str = ""


def emit(
    name: str, setup: list[str], body: list[str], trips: int, unroll: int
) -> Routine:
    if trips % unroll:
        raise ValueError(f"{name}: incomplete group")
    n = trips // unroll
    prefix = [*setup, f"mov x17,#{n}"]
    loop = [*body * unroll, "subs x17,x17,#1", "b.ne 1b"]
    return Routine(
        name,
        len(prefix) + n * len(loop) + 1 + 5,
        "\n".join(
            [
                ".p2align 6",
                f".global {name}",
                f".type {name},%function",
                name + ":",
                *prefix,
                "1:",
                *loop,
                "ret",
                f".size {name},.-{name}",
            ]
        ),
    )


def pin(full: bool) -> Routine:
    """Sample the same offset on eight different lines without moving the source."""
    init = [
        "ptrue p0.h" if full else "ptrue p0.h,vl8",
        *(f"mov x{i + 2},#{i * 64}" for i in range(1, 8)),
    ]
    loads = [
        "ld1b {z0.h},p0/z,[x0]",
        *(f"ld1b {{z{i}.h}},p0/z,[x0,x{i + 2}]" for i in range(1, 8)),
    ]
    stores = (
        [f"st1h {{z{i}.h}},p0,[x2,#{i},mul vl]" for i in range(8)]
        if full
        else [f"stp q{i},q{i + 1},[x2,#{16 * i}]" for i in range(0, 8, 2)]
    )
    step = 256 if full else 128
    return emit(
        f"pin{step}", init, [*loads, *stores, f"add x2,x2,#{step}"], 8192 // step, 4
    )


def hybrid(v: int, x: int, real: bool, layout: str, g: int) -> Routine:
    step = v * 32 + x * 16
    if 6144 % step or not 0 <= v <= 8 or not 0 <= x <= 8:
        raise ValueError("illegal mix")
    init = ["ptrue p0.d"]
    body = []
    if not real:
        init += ["ld1rd {z0.d},p0/z,[x0]", "ldr x3,[x0]"]
    else:
        body += [f"ld1w {{z{i}.d}},p0/z,[x0,#{i},mul vl]" for i in range(v)]
    order = list(range(v))
    if layout == "skip":
        order = [*order[::2], *order[1::2]]
    for j in range(max(v, x)):
        if j < v:
            i = order[j]
            body.append(f"st1d {{z{i if real else 0}.d}},p0,[x2,#{i},mul vl]")
        if j < x and layout == "zip":
            scalar(body, v, j, real)
    if layout != "zip":
        for j in range(x):
            scalar(body, v, j, real)
    if real:
        body.append(f"add x0,x0,#{step // 2}")
    body.append(f"add x2,x2,#{step}")
    name = f"{'wide' if real else 'fill'}_{v}_{x}_{layout}_{g}"
    return emit(name, init, body, 6144 // step, g)


def scalar(body: list[str], v: int, j: int, real: bool) -> None:
    off = 32 * v + 16 * j
    if real:
        k = 3 + 2 * (j % 7)
        body.append(f"ldp w{k},w{k + 1},[x0,#{off // 2}]")
        pair = f"x{k},x{k + 1}"
    else:
        pair = "x3,x3"
    body.append(f"stp {pair},[x2,#{off}]")


@dataclass(frozen=True, slots=True)
class Case:
    routine: Routine
    source: int
    dest: int
    signed: bool
    size: int
    offset: int
    skew: int = 0
    pitch: int = 0
    form: str = ""

    @property
    def name(self) -> str:
        return f"{self.routine.name}_r{self.offset}_w{self.skew}"

    def record(self) -> str:
        params = [
            CALLS,
            0,
            self.source,
            self.dest,
            int(self.signed),
            self.size,
            self.offset,
            self.skew,
            self.pitch,
        ]
        return (
            '{"'
            + self.name
            + '",'
            + self.routine.name
            + ","
            + ",".join(map(str, params))
            + "},"
        )

    def retired(self, vl: int) -> int:
        if vl != 32:
            raise ValueError("requires 32-byte VL")
        return self.routine.insns

    def forecast(self) -> int:
        """One tick for each nominal full load spanning a 64-byte boundary."""
        if not self.form:
            return self.size // 32
        length = 32 if self.form == "a" else 16
        base = {"a": 256, "p": 384, "s": 512}[self.form]
        width = 32 * self.source // self.dest
        crossings = 0
        for j in range(self.size // length):
            pos = self.offset + (
                64 * (j % 8) if self.pitch else j * length * self.source // self.dest
            )
            crossings += int(pos % 64 + width > 64)
        return base + crossings


def panel() -> Iterator[Case]:
    for c in portbench.SCORED:
        if c.g != 8:
            continue
        retired = c.expected(32)
        if retired is None:
            raise ValueError(c.symbol)
        p = c.pair
        for shift in range(0, 16, p.source // 8):
            yield Case(
                Routine(c.symbol, retired),
                p.source // 8,
                p.dest // 8,
                p.signed,
                8192,
                shift,
                form=c.form,
            )
    for full in (False, True):
        for shift in range(64):
            yield Case(
                pin(full),
                1,
                2,
                False,
                8192,
                shift,
                pitch=32 if full else 16,
                form="a" if full else "p",
            )
    for v, x in ((0, 8), (8, 0), (4, 8), (4, 4), (6, 4), (8, 8), (7, 2), (5, 2)):
        for real in (False, True):
            for layout in ("row", "skip", "zip"):
                if x == 0 and layout == "zip" or v == 0 and layout != "row":
                    continue
                for g in (1, 4):
                    for skew in (0, 16):
                        yield Case(
                            hybrid(v, x, real, layout, g),
                            4 if real else 0,
                            8,
                            False,
                            6144,
                            0,
                            skew,
                        )


CASES = tuple(panel())
ROSTER = {c.name: c.retired for c in CASES}
FUNCS = {c.routine.name: c.routine for c in CASES}
if len(ROSTER) != len(CASES):
    raise ValueError("reused name")


def inputs() -> tuple[str, str]:
    header = "\n".join(
        [
            *(f"extern transform {n};" for n in FUNCS),
            "static const struct cell suite[]={",
            *(c.record() for c in CASES),
            "};",
            "",
        ]
    )
    source = "\n".join(
        [
            ".set TOURNAMENT,1",
            crucible.SOURCE.read_text(),
            portbench.SOURCE.read_text(),
            ".text",
            *(f.source for f in FUNCS.values() if f.source),
            '.section .note.GNU-stack,"",%progbits',
            "",
        ]
    )
    return header, source


def build(tmp: Path, target: Path) -> dict[str, str]:
    h, s = inputs()
    (tmp / "offsets.h").write_text(h)
    asm = tmp / "breach.S"
    asm.write_text(s)
    run(
        [
            *BULK,
            "clang",
            *PROBE_FLAGS,
            transfer.ARCH,
            "-I",
            forge.SHARED,
            "-I",
            tmp,
            *SOURCES[:2],
            asm,
            "-o",
            target,
        ],
        check=True,
    )
    elf = executable(target)
    return {n: digest(elf.function(n)) for n in (*FUNCS, "relay")}


def freeze(symbols: dict[str, str], worker: str) -> dict[str, object]:
    h, s = inputs()
    return {
        "inputs": {str(f.relative_to(ROOT)): digest(f.read_bytes()) for f in SOURCES},
        "header": digest(h.encode()),
        "asm": digest(s.encode()),
        "worker": worker,
        "symbols": symbols,
        "columns": ["retired", "ticks_or_minimum"],
        "forecasts": {c.name: [c.routine.insns, c.forecast()] for c in CASES},
    }


def audit() -> str:
    evidence = json.loads(LOCK.read_bytes())
    if freeze(evidence["symbols"], evidence["worker"]) != evidence:
        raise ValueError("breach panel changed")
    other = json.loads(portbench.LOCK.read_bytes())
    for n, f in FUNCS.items():
        if not f.source and evidence["symbols"][n] != other["symbols"][n]:
            raise ValueError(f"changed function: {n}")
    return evidence["worker"]
