"""Freeze low-128 and scalable widening on the same executable."""

import json
from collections.abc import Iterator, Mapping
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from subprocess import run

import crucible
import forge
import forgestudy
import transfer
from arm import PROBE_FLAGS
from clockwork import digest, executable
from gate import BULK, ROOT
from widen import LIB, PAIRS, Pair

SOURCE = LIB / "falx.S"
SHIFTS = range(4)
CALLS = 16384
HERE = transfer.HERE
DATA = transfer.DATA
INPUTS = (
    SOURCE,
    crucible.SOURCE,
    LIB / "widen.S",
    forge.HERE / "relay.S",
    forge.CONTROL,
    forge.HERE / "special.c",
    HERE / "port.c",
    forge.SHARED / "trials.h",
    forge.SHARED / "counters.h",
)
LOCK = DATA / "port.json"


@dataclass(frozen=True, slots=True)
class Case:
    pair: Pair
    symbol: str
    form: str = ""
    g: int = 8

    @property
    def sectors(self) -> int:
        return forge.sectors(self.g)

    @property
    def key(self) -> str:
        row = min(transfer.UNROLLS, key=lambda n: (abs(n - self.g), -n))
        return {"p": "z440", "s": "z404", "a": "a404"}[self.form] + f"_{row}"

    def expected(self, vl: int) -> int | None:
        if not self.form:
            return None
        if self.form in ("p", "s"):
            return (
                forgestudy.retired(crucible.Strip(self.pair, self.g), self.form == "s")
                + 5
            )
        n = self.sectors * 16
        block = 8 * self.g * vl
        if n % block:
            raise ValueError(f"{self.symbol}: incomplete vector group")
        return 3 + int(self.g > 1) + (n // block) * (18 * self.g + 2) + 5

    def model(self) -> int:
        return self.sectors * {"p": 9, "s": 10, "a": 8}[self.form] // 16

    def port(self, anchor: transfer.Calibration) -> Fraction:
        return anchor.times[self.key] * self.sectors / 512

    def declare(self) -> str:
        p = self.pair
        return f"CAST({self.symbol},{p.source // 8},{p.dest // 8},{int(p.signed)},{self.sectors})"


def arms() -> Iterator[Case]:
    for p in PAIRS:
        for g in range(1, 9):
            for f in crucible.FORMS:
                yield Case(p, crucible.Strip(p, g).symbol(f), f, g)
        for shift in SHIFTS:
            yield Case(p, f"falx_{shift}_{p.tag}", "a", 1 << shift)
        yield Case(p, p.symbol)
        yield Case(p, f"clang_{p.tag}")
        yield Case(p, f"fixed_{p.tag}")
    for name in ("neon", "scalable", "scatter", "weave"):
        yield Case(forge.LATIN, name)


CASES = tuple(arms())
ROSTER = {c.symbol: c.expected for c in CASES}
SCORED = tuple(c for c in CASES if c.form)
FALX = tuple(c for c in CASES if c.form == "a")


def matrix() -> str:
    return "".join(c.declare() + "\n" for c in CASES)


def build(tmp: Path, output: Path) -> dict[str, str]:
    (tmp / "matrix.h").write_text(matrix())
    source = tmp / "contenders.S"
    source.write_text(
        ".set TOURNAMENT,1\n.set CONTEST,1\n"
        + crucible.SOURCE.read_text()
        + SOURCE.read_text()
    )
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
            HERE / "port.c",
            forge.HERE / "relay.S",
            forge.CONTROL,
            forge.HERE / "special.c",
            source,
            LIB / "widen.S",
            "-o",
            output,
        ],
        check=True,
    )
    image = executable(output)
    return {name: digest(image.function(name)) for name in (*ROSTER, "relay")}


def predictions(h: transfer.Server) -> dict[str, list[int]]:
    anchor = h.calibration()
    result = {}
    for c in SCORED:
        f = c.port(anchor)
        n = c.expected(h.vl)
        if n is None:
            raise ValueError(c.symbol)
        result[c.symbol] = [n, c.model(), f.numerator, f.denominator]
    return result


def freeze(symbols: Mapping[str, str], worker: str) -> dict[str, object]:
    return {
        "inputs": {str(f.relative_to(ROOT)): digest(f.read_bytes()) for f in INPUTS},
        "matrix": digest(matrix().encode()),
        "worker": worker,
        "symbols": symbols,
        "columns": [
            "instructions",
            "original",
            "transfer_numerator",
            "transfer_denominator",
        ],
        "predictions": {h.instance: predictions(h) for h in transfer.HOSTS},
        "faster": {
            h.instance: ("full" if h.generation == 3 else "paired")
            for h in transfer.HOSTS
        },
    }


def audit(candidates: Mapping[str, bytes]) -> str:
    evidence = json.loads(LOCK.read_bytes())
    if freeze(evidence["symbols"], evidence["worker"]) != evidence:
        raise ValueError("port inputs or predictions changed")
    for k, v in candidates.items():
        if evidence["symbols"][k] != digest(v):
            raise ValueError(f"{k}: proof differs from measured function")
    return evidence["worker"]
