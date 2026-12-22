"""Generate the matched, sustained and time-resolved arms of Crucible."""

import json
from dataclasses import dataclass
from pathlib import Path
from subprocess import run
from typing import Any

import crucible
import widen
from arm import PROBE_FLAGS
from clockwork import digest, executable
from gate import BULK, EVIDENCE, ROOT
from widen import LIB, PAIRS, Pair

DATA = EVIDENCE / "crucible"
HERE = ROOT / "calibration/crucible"
SHARED = ROOT / "calibration/schedule"
CONTROL = ROOT / "calibration/widen/control.c"
SOURCES = (
    HERE / "panel.c",
    HERE / "special.c",
    HERE / "relay.S",
    SHARED / "counters.h",
    CONTROL,
    crucible.SOURCE,
    LIB / "widen.S",
)
CALLS = 131072
TOURS = 3
QUARTER = 32768
LATIN = PAIRS[0]
PACES = (
    "rest16",
    "rest32",
    "rest64",
    "rest96",
    "rest128",
    "rest192",
    "rest256",
    "rest512",
)


@dataclass(frozen=True, slots=True)
class Cell:
    pair: Pair
    name: str
    sectors: int = 512

    @property
    def driver(self) -> str:
        return self.name if self.name in PACES else "relay"

    @property
    def symbol(self) -> str:
        return "strip_p8_u8_16" if self.name in PACES else self.name

    def initializer(self) -> str:
        p = self.pair
        return (
            f'{{"{self.name}",{self.symbol},{self.driver},'
            f"{p.source // 8},{p.dest // 8},{int(p.signed)},{self.sectors}}}"
        )


def sectors(g: int) -> int:
    return 8 * g * ((64 + g // 2) // g)


def doublets() -> list[tuple[Cell, Cell]]:
    items = []
    for k in crucible.STRIPS:
        q = sectors(k.g)
        items.append((Cell(k.pair, k.symbol("p"), q), Cell(k.pair, k.symbol("s"), q)))
    for p in PAIRS:
        items.append((Cell(p, f"clang_{p.tag}"), Cell(p, f"fixed_{p.tag}")))
    for a, b in zip(PAIRS[::2], PAIRS[1::2], strict=True):
        items.append((Cell(a, a.symbol), Cell(b, b.symbol)))
    extra = (
        "neon",
        "scalable",
        "scatter",
        "weave",
        "nontemporal_p8_u8_16",
        "coldsplit_u8_16",
        *PACES,
    )
    for u, v in zip(extra[::2], extra[1::2], strict=True):
        items.append((Cell(LATIN, u), Cell(LATIN, v)))
    return items


def matrix() -> str:
    rows = doublets()
    names = sorted({c.symbol for r in rows for c in r})
    return "\n".join(
        [
            *(f"extern transform {s};" for s in names),
            *(f"extern drive {s};" for s in ("relay", *PACES)),
            "static const struct cell suite[][2]={",
            *("{" + a.initializer() + "," + b.initializer() + "}," for a, b in rows),
            "};",
            "",
        ]
    )


def build(tmp: Path, target: Path) -> dict[str, str]:
    (tmp / "matrix.h").write_text(matrix())
    strip = tmp / "contest.S"
    strip.write_text(".set TOURNAMENT, 1\n" + crucible.SOURCE.read_text())
    np = tmp / "nontemporal.S"
    np.write_text(
        crucible.SOURCE.read_text()
        .replace("strip_", "nontemporal_")
        .replace("stp ", "stnp ")
    )
    twin = widen.twins(tmp / "break.S")
    twin.write_text(twin.read_text().replace("split_", "coldsplit_"))
    run(
        [
            *BULK,
            "clang",
            *PROBE_FLAGS,
            "-mcpu=neoverse-v3",
            "-I",
            SHARED,
            "-I",
            tmp,
            HERE / "panel.c",
            HERE / "special.c",
            HERE / "relay.S",
            CONTROL,
            strip,
            np,
            LIB / "widen.S",
            twin,
            "-o",
            target,
        ],
        check=True,
    )
    image = executable(target)
    symbols = {name for row in doublets() for c in row for name in (c.symbol, c.driver)}
    return {s: digest(image.function(s)) for s in sorted(symbols | {"chain"})}


def freeze(symbols: dict[str, str], worker: str) -> dict[str, Any]:
    return {
        "inputs": {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in SOURCES},
        "matrix": digest(matrix().encode()),
        "symbols": symbols,
        "worker": worker,
    }


def audit(seal: crucible.Seal) -> str:
    lock = json.loads((DATA / "freeze.json").read_text())
    if freeze(lock["symbols"], lock["worker"]) != lock or any(
        digest(code) != lock["symbols"][s] for s, code in seal.bodies.items()
    ):
        raise ValueError("changed Crucible matrix, worker sources or certified bytes")
    return str(lock["worker"])


def probe(tmp: Path, target: Path) -> None:
    actual = freeze(build(tmp, target), digest(target.read_bytes()))
    if json.loads((DATA / "freeze.json").read_text()) != actual:
        raise ValueError("Crucible worker differs from measured build")
