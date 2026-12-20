"""Generate the independent-transfer pilot for the V3 issue model."""

from collections.abc import Iterable, Iterator
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from arm import PROBE_FLAGS
from gate import BULK, ROOT

LAB = ROOT / "calibration/schedule"
PILOT = (
    "P",
    "X",
    "Q",
    "S",
    "T",
    "PPX",
    "PXX",
    "PX",
    "PPQ",
    "PQQ",
    "PQ",
    "PPPS",
    "PPSS",
    "PPQS",
    "PPXXS",
    "PPPT",
    "QQQT",
    "PQPQT",
    "QPQPX",
    "PPXPSX",
    "XXXS",
    "PPPXXSS",
    "PPQQST",
    "QQQQTT",
    "PPPPSS",
)
UNROLL = 32


def transfers(word: str, layout: str = "stride") -> list[str]:
    body = []
    seen = [0, 0, 0]
    stream = (
        "".join(op * 4 for op in word) * (UNROLL // 4)
        if layout == "grouped"
        else word * UNROLL
    )
    for i, op in enumerate(stream):
        x = 4 + 2 * (i % 6)
        v = i % 8
        base = 0 if op in "ST" else 2 if op == "Q" else 1
        position = {
            "stride": i,
            "dense": seen[base],
            "grouped": seen[base],
            "fixed": 0 if base else seen[base],
            "skip": i + i // len(word),
        }[layout]
        seen[base] += 1
        offset = 16 * (position % 32)
        body.append(
            {
                "P": f"ldp x{x}, x{x + 1}, [x1, #{offset}]",
                "X": f"ldr x{x}, [x1, #{offset}]",
                "Q": f"ldr q{v}, [x2, #{offset}]",
                "S": f"stp x16, x17, [x0, #{offset}]",
                "T": f"str q16, [x0, #{offset}]",
            }[op]
        )
    return body


def loop(name: str, body: list[str]) -> str:
    return "\n".join(
        [
            ".p2align 6",
            f".global {name}",
            f".type {name}, %function",
            f"{name}:",
            "1:",
            *body,
            "subs x3, x3, #1",
            "b.ne 1b",
            "ret",
            f".size {name}, .-{name}",
            "",
        ]
    )


FOLLOWUP = (
    "P",
    "PPX",
    "PXX",
    "PPQ",
    "PQQ",
    "PQ",
    "QQQT",
    "QQQQTT",
    "PPSS",
    "PPPPSS",
    "PPPXXSS",
    "PPQQST",
    "PPXXS",
    "PPQS",
    "XXXS",
    "QPQPX",
)
ORDER = (
    "PQPQST",
    "PQSPQT",
    "PQPSTQ",
    "PPSQQT",
    "PSTPQQ",
    "QQTPPS",
    "PPXPSXS",
    "PPSPXXS",
    "PXPSPXS",
    "QQTQQT",
    "QTTQQQ",
    "QSQQSQ",
)


def words(pilot: bool) -> dict[str, str]:
    if pilot:
        return dict.fromkeys(PILOT, "stride")
    return {
        f"{word}_{layout}": layout
        for word in FOLLOWUP
        for layout in ("stride", "dense", "fixed", "skip", "grouped")
    } | {f"{word}_dense": "dense" for word in ORDER}


def experiments(first: bool) -> Iterator[tuple[str, int, list[str]]]:
    for name, layout in words(first).items():
        yield name, UNROLL, transfers(name.split("_")[0], layout)


def link(output: Path, probes: Iterable[tuple[str, int, list[str]]]) -> None:
    with TemporaryDirectory() as td:
        tmp = Path(td)
        lines = [".text"]
        roster = []
        for name, unroll, body in probes:
            lines.append(loop(name, body))
            roster.append(f"CASE({name}, {unroll}, {len(body) + 2})\n")
        (tmp / "cases.h").write_text("".join(roster))
        code = tmp / "suite.S"
        code.write_text("\n".join(lines))
        run(
            [
                *BULK,
                "clang",
                *PROBE_FLAGS,
                "-I",
                tmp,
                LAB / "driver.c",
                code,
                "-o",
                output,
            ],
            check=True,
        )
