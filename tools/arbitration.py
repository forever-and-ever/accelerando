"""Intervene on unroll, entry and data dependence without changing the bank pattern."""

from collections.abc import Iterator
from itertools import permutations, product
from pathlib import Path
from struct import iter_unpack
from subprocess import run
from tempfile import TemporaryDirectory

import bitmap
from arm import PROBE_FLAGS
from gate import BULK, ROOT

# (A, B, destination) in units of 16 bytes. Numeric names count common sectors in pilot fits
# in A:B, A:D, B:D order. Grouping and knots use literal offsets.
PHASES = {
    "000": (2, 4, 0),
    "100": (2, 3, 0),
    "200": (2, 2, 0),
    "020": (0, 4, 0),
    "010": (1, 4, 0),
    "011": (7, 1, 0),
    "211": (1, 1, 0),
    "112": (1, 0, 0),
    "222": (0, 0, 0),
    "far": (5, 7, 3),
    "near": (3, 3, 3),
}
LENGTHS = (1, 2, 3, 4, 6, 8, 12, 16, 20, 24, 29, 31)
BASES = ((0, 1, 2), (12, 13, 14), (15, 16, 17), (19, 20, 21), (22, 23, 24))


def block(
    k: str,
    code: bytes,
    n: int,
    entry: int | None = None,
    loads: bool = False,
    *,
    name: str = "",
    offsets: tuple[int, ...] = (),
) -> bitmap.Case:
    if offsets and (
        len(offsets) != n or any(x < 0 or x > 30 * 128 or x % 16 for x in offsets)
    ):
        raise ValueError("invalid store slots")
    if not 1 <= n <= 31 or k not in bitmap.GRID:
        raise ValueError("unexpected unroll factor or body")
    words = [w for (w,) in iter_unpack("<I", code[:-4])]
    if loads:
        words = words[: 4 if k == "scalar" else 2]
    ops = []
    for i in range(n):
        for w in words:
            if w & 0xFFC00000 in (0xA9400000, 0xA9000000, 0xAD400000, 0xAD000000):
                scale = 16 if w & (1 << 26) else 8
                base = w >> 5 & 31
                offset = offsets[i] if offsets and base == 0 else 128 * i
                j = (offset + 512) // 1024
                off = (w >> 15 & 127) + (offset - 1024 * j) // scale
                if not -64 <= off < 64 or base not in range(3):
                    raise ValueError("invalid pair displacement")
                w = (
                    (w & ~((127 << 15) | (31 << 5)))
                    | ((off & 127) << 15)
                    | BASES[j][base] << 5
                )
            ops.append(f".inst {w:#x}")
    setup = [
        "mov x11,x3",
        "stp x19,x20,[sp,#-48]!",
        "stp x21,x22,[sp,#16]",
        "stp x23,x24,[sp,#32]",
    ]
    setup.extend(
        f"add x{reg},x{source},#{1024 * j}"
        for j, row in enumerate(BASES[1:], 1)
        for source, reg in enumerate(row)
    )
    restore = ("ldp x23,x24,[sp,#32]", "ldp x21,x22,[sp,#16]", "ldp x19,x20,[sp],#48")
    name = name or f"{k}_{n}"
    if entry is not None:
        name += f"_e{entry}"
        # Move the barrier, not the loop alignment.
        setup += ["nop"] * (15 - entry) + ["isb"] + ["nop"] * entry
    return bitmap.Case(name, (), setup, ops, "x11", restore)


WORDS = (
    "kgchjidhagcfbekgbdkjihecib",
    "eglfdailhfgliecbliakbchjdf",
    "mkcjgkimhbcdhkcfegalfeihbe",
    "mhdnakjilkbhfdjcmegclfjidk",
    "ekcbjfngpaicomidbflpkocnah",
    "ebgrilshtpbfoelkjamdnlgcfq",
    "ghkcfdkaehkibdhgbkifaejiahjcd",
    "hdgfahjfihajchkjiedakhedfblgj",
    "kihdfiemdflmgkebafhgciklaemjc",
    "jcngkihlgabdgjnfhcaemdbnakehf",
    "lhkdlpbefgindhjcpaebopmkhndmg",
    "gjhlasgoikjenrqcpjdbrotmenfht",
    "jcbageidfghkfbechgfdcijeahibcdi",
    "kjaglehbijdbhklcghaecfilgeadbie",
    "jfcikfaligbmedhlfeibgkdclimedik",
    "chblfcmaecjklgikhafgnmfijdahkln",
    "kjglokdpefnlamigoefjcplnhpecabf",
    "knpmjsehrnaobkcfqdporinfabkjtlg",
)
CLEAR = tuple(permutations(range(0, 8, 2), 3))
EXPERIMENTS = ("arbitrage", "arbl", "grouping", "reuse", "rows", "knots")
type Locations = dict[str, tuple[int, int, int]]
type Loop = tuple[bitmap.Case, int, Locations, tuple[int, ...]]


def slots(word: str) -> tuple[int, ...]:
    return tuple(ord(x) - ord("a") for x in word)


def loops(k: str, raw: bytes, experiment: str) -> Iterator[Loop]:
    match experiment:
        case "arbitrage" | "arbl":
            loads = experiment == "arbl"
            for n in LENGTHS:
                yield block(k, raw, n, loads=loads), n, PHASES, ()
            if not loads:
                for e in range(12):
                    yield (
                        block(k, raw, 12, e),
                        12,
                        {p: PHASES[p] for p in ("000", "100", "020", "222")},
                        (),
                    )
        case "grouping":
            grid = {
                f"{a}{b}{d}": (a, b, d) for a, b, d in product(range(0, 8, 2), repeat=3)
            }
            for n in (12, 13, 21):
                yield block(k, raw, n), n, grid, ()
        case "rows" if k == "scalar":
            phases = {p: PHASES[p] for p in ("000", "222", "010")}
            for n, p, distinct, together in product(
                range(3, 16), (0, 32, 64), (1, 0), (1, 0)
            ):
                offsets = []
                for i in range(2 * n):
                    x, y = divmod(i, 2) if together else (i % n, i // n)
                    offsets.append(128 * (x + y * n * distinct) + p * y)
                name = f"w_scalar_n{n}_p{p}d{distinct}t{together}"
                yield (
                    block(k, raw, 2 * n, name=name, offsets=tuple(offsets)),
                    2 * n,
                    phases,
                    (),
                )
        case "reuse" if k == "scalar":
            phases = {p: PHASES[p] for p in ("000", "100", "222")} | {"none": (4, 6, 0)}
            for row in (
                (ROOT / "calibration/schedule/orders.tsv").read_text().splitlines()
            ):
                name, word = row.split()
                offsets = tuple(x * 128 for x in slots(word))
                yield (
                    block(k, raw, 27, name=f"w_scalar_{name}", offsets=offsets),
                    27,
                    phases,
                    (),
                )
        case "knots":
            grid = (
                {f"{a}{b}{d}": (a, b, d) for a, b, d in CLEAR} | {"000": (0, 0, 0)}
                if k == "scalar"
                else {"240": (2, 4, 0)}
            )
            for i, word in enumerate(WORDS):
                dest = slots(word)
                if (
                    len(set(dest)) != (11, 12, 13, 14, 16, 20)[i % 6]
                    or len(dest) != (26, 29, 31)[i // 6]
                ):
                    raise ValueError("wrong store pattern")
                offsets = tuple(x * 128 for x in dest)
                yield (
                    block(k, raw, len(word), name=f"{k}_{i}", offsets=offsets),
                    len(word),
                    grid,
                    dest,
                )


def link(output: Path, experiment: str) -> dict[str, tuple[int, int]]:
    if experiment not in EXPERIMENTS:
        raise ValueError("unknown history experiment")
    with TemporaryDirectory() as td:
        tmp = Path(td)
        table = []
        cases = []
        expected = {}
        destinations = []
        bodies = bitmap.bodies(tmp)
        for k in bitmap.GRID:
            for c, n, labels, dest in loops(k, bodies[k], experiment):
                cases.append(c)
                for label, (a, b, d) in labels.items():
                    key = f"{c.name}_{label}"
                    table.append(
                        f"CELL({key},{c.name},{n},{c.retired},{16 * d},{16 * a},{16 * b})\n"
                    )
                    expected[key] = (n, c.retired)
                    if dest:
                        destinations.append("{" + ",".join(map(str, dest)) + "},\n")
        (tmp / "cases.h").write_text("".join(table))
        if experiment in ("grouping", "reuse", "rows"):
            # These exploratory sweeps predate the loop answer checker.
            source = tmp / "suite.S"
            source.write_text(".text\n" + "\n".join(c.asm() for c in cases))
            run(
                [
                    *BULK,
                    "clang",
                    *PROBE_FLAGS,
                    "-DGRID",
                    "-I",
                    tmp,
                    ROOT / "calibration/schedule/driver.c",
                    source,
                    "-o",
                    output,
                ],
                check=True,
            )
        else:
            flags = ["-DGRID"]
            if experiment == "arbl":
                flags.append("-DREAD_ONLY")
            if destinations:
                (tmp / "destinations.h").write_text("".join(destinations))
                flags.append("-DDESTINATIONS")
            bitmap.link(tmp, output, cases, *flags)
        return expected
