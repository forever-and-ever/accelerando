"""Generate whole HVA fill functions, including matched local-window collisions."""

import re
from collections import Counter
from collections.abc import Iterator, Mapping
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
from subprocess import run

import transfer
from arm import PROBE_FLAGS
from clockwork import digest, executable
from gate import BULK, EVIDENCE, ROOT

HERE = ROOT / "calibration/braid"
DATA = EVIDENCE / "braid"
SOURCES = (
    HERE / "pattern.c",
    HERE / "drive.S",
    transfer.forge.SHARED / "trials.h",
    transfer.forge.SHARED / "counters.h",
)
CELLS = 256
KEYS = {3: (16, 4), 4: (11, 5), 5: (10, 6)}


@dataclass(frozen=True, slots=True)
class Pattern:
    name: str
    word: str

    def __post_init__(self) -> None:
        if not (1 <= len(self.word) <= 4096 and re.fullmatch(r"[ps]+", self.word)):
            raise ValueError("expected 1 to 4096 cells: p (paired) or s (split)")
        if not re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_]*", self.name):
            raise ValueError(self.name)

    def retired(self, _: int) -> int:
        return 2 * len(self.word) + self.word.count("s") + 1 + 4

    def price(self, depth: int) -> int:
        i = self.word.find("p")
        if i < 0:
            return len(self.word)
        cyclic = self.word[i + 1 :] + self.word[:i]
        return len(self.word) + sum(min(depth, len(gap)) for gap in cyclic.split("p"))

    def body(self) -> str:
        lines = [
            ".p2align 6",
            f".global {self.name}",
            f".type {self.name},%function",
            self.name + ":",
        ]
        for cell in self.word:
            if cell == "p":
                lines.append("stp q0,q1,[x0]")
            else:
                lines.extend(["str q0,[x0]", "str q1,[x0,#16]"])
            lines.append("add x0,x0,#32")
        return "\n".join([*lines, "ret", f".size {self.name},.-{self.name}"])


def twins(count: int, run: int) -> tuple[Pattern, Pattern]:
    """Reserve S^run at both ends, and after every P."""
    prefix = "s" * run
    stamp = "p" + prefix
    tail = CELLS - run - count * (run + 1)
    if tail < 0:
        raise ValueError("insufficient room for history")
    clustered = prefix + stamp * count + "s" * tail
    space, extra = divmod(CELLS - count, count)
    gaps = [space + (j < extra) for j in range(count)]
    if gaps[-1] >= 2 * run:
        gaps[-1] -= run
    else:
        gaps = [run + tail // count + (j < tail % count) for j in range(count)]
    scattered = prefix + "".join("p" + "s" * gap for gap in gaps)
    key = f"{count}_{run}"
    return Pattern("block_" + key, clustered), Pattern("drum_" + key, scattered)


def arms() -> Iterator[Pattern]:
    yield Pattern("pairs", "p" * CELLS)
    yield Pattern("singles", "s" * CELLS)
    for count in COUNTS:
        for history in GAPS:
            yield from twins(count, history)
    for seed in ("A", "B", "C"):
        by_hash = sorted(
            range(CELLS), key=lambda j: sha256(f"{seed}.{j}".encode()).digest()
        )
        for count in (1, 2, 3, 5, 7, 9, 13, 17, 23, 29, 41, 67, 89, 113, 151, 199, 251):
            mask = set(by_hash[:count])
            yield Pattern(
                f"scatter_{seed}_{count}",
                "".join("p" if i in mask else "s" for i in range(CELLS)),
            )


COUNTS = (8, 10, 11, 12, 16, 24)
GAPS = range(1, 10)
CASES = tuple(arms())
ROSTER = {p.name: p.retired for p in CASES}


def assembly(cases: tuple[Pattern, ...]) -> str:
    return (
        ".text\n"
        + "\n".join(case.body() for case in cases)
        + '\n.section .note.GNU-stack,"",%progbits\n'
    )


def build(tmp: Path, target: Path) -> dict[str, bytes]:
    (tmp / "arms.h").write_text("".join(f"RUN({case.name})\n" for case in CASES))
    source = tmp / "arms.S"
    source.write_text(assembly(CASES))
    run(
        [
            *BULK,
            "clang",
            *PROBE_FLAGS,
            transfer.ARCH,
            "-I",
            transfer.forge.SHARED,
            "-I",
            tmp,
            *SOURCES[:2],
            source,
            "-o",
            target,
        ],
        check=True,
    )
    image = executable(target)
    return {p.name: image.function(p.name) for p in CASES}


def windows(code: bytes, n: int) -> Counter[bytes]:
    return Counter(code[i : i + 4 * n] for i in range(0, len(code) - 4 * n + 1, 4))


def limit(x: bytes, y: bytes, bound: int) -> int:
    """Largest guaranteed window width in 0..bound (monotone over all lengths)."""
    for j in range(1, bound + 1):
        if windows(x, j) != windows(y, j):
            return j - 1
    return bound


def forecast(bodies: Mapping[str, bytes], worker: str) -> dict[str, object]:
    for k, h in KEYS.values():
        a, b = twins(k, h)
        if limit(bodies[a.name], bodies[b.name], 3 * h + 1) != 3 * h + 1:
            raise ValueError(f"{a.name}: instruction-window mismatch")
    return {
        "inputs": {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in SOURCES},
        "sha256": worker,
        "depths": {host.instance: host.depth for host in transfer.HOSTS},
        "cells": {
            p.name: {
                "word": p.word,
                "sha256": digest(bodies[p.name]),
                "forecast": [p.price(server.depth) for server in transfer.HOSTS],
            }
            for p in CASES
        },
    }


def manifest(tmp: Path, target: Path) -> dict[str, object]:
    bodies = build(tmp, target)
    return forecast(bodies, digest(target.read_bytes()))
