"""Check direct calls, path lengths and complete batches before comparing medians."""

from collections.abc import Iterable
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from statistics import median_low
from struct import iter_unpack

import cycles
from clockwork import digest
from linked import Image
from series import ROUNDS, contents


@dataclass(frozen=True, slots=True)
class Body:
    name: str
    code: bytes
    trips: int = 1

    @property
    def retired(self) -> int:
        """Zero or one B.NE or B.LO back edge and no tail path. Count the actual linked instructions."""
        words = [w for (w,) in iter_unpack("<I", self.code)]
        offsets = [
            (w >> 5 & 0x7FFFF) - 0x80000
            for w in words
            if w & 0xFF00001F in (0x54000001, 0x54000003)
        ]
        if self.trips == 1 and not offsets and words[-1] == 0xD65F03C0:
            return len(words)
        if (
            len(offsets) != 1
            or not -len(words) < offsets[0] < 0
            or words[-1] != 0xD65F03C0
        ):
            raise ValueError(f"{self.name}: expected one counted B.NE or B.LO and RET")
        return len(words) + (1 - offsets[0]) * (self.trips - 1)

    def summary(self) -> dict[str, int | str]:
        return {
            "bytes": len(self.code),
            "retired": self.retired,
            "sha256": digest(self.code),
        }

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


def direct(
    exe: Path, bodies: Iterable[Body], calls: Iterable[tuple[str, str, str]]
) -> dict[str, str]:
    image = Image.read(exe, machine=183)
    for fn in bodies:
        if image.function(fn.name) != fn.code:
            raise ValueError(
                f"{fn.name}: measurement body differs from certificate or control"
            )
    callers = {}
    for kind, loop, symbol in calls:
        code = bytearray(image.function(loop))
        start = image.symbols[loop]
        target = image.symbols[symbol]
        branches = []
        for i, (word,) in enumerate(iter_unpack("<I", code)):
            if word >> 26 == 0b100101:
                displacement = word & 0x3FFFFFF
                if displacement >= 0x2000000:
                    displacement -= 0x4000000
                branches.append(start + 4 * (i + displacement))
                code[4 * i : 4 * i + 4] = (0x94000000).to_bytes(4, "little")
        if branches != [target]:
            raise ValueError(f"{loop}: wrong direct-call target")
        if callers.setdefault(kind, code.hex()) != code.hex():
            raise ValueError(f"{loop}: caller body differs within cohort")
    return callers


@dataclass(frozen=True, slots=True)
class Batch:
    name: str
    calls: int
    instructions: int
    burst: int = 1


HEADER = (
    "round\tvariant\tburst\tcalls\tstart\tns\tcycles\tinstructions\tenabled\trunning"
)


@dataclass(frozen=True, slots=True)
class Timing:
    cycles: Fraction
    ns: Fraction
    under400: Fraction


def read(
    suite: list[Batch], path: Path, *, recorded: bool = False
) -> dict[str, Timing]:
    data = contents(path)
    header, *rows = data.decode("ascii").splitlines()
    if recorded:
        cycles.identity(path, data, len(rows))
    if header != HEADER or len(rows) != ROUNDS * sum(c.burst for c in suite):
        raise ValueError(f"{path}: wrong header or cohort size")
    if len({c.name for c in suite}) != len(suite):
        raise ValueError("duplicate timing labels")
    samples: dict[str, list[tuple[int, int]]] = {c.name: [] for c in suite}
    records = iter(rows)
    stop = 0
    for trial in range(ROUNDS):
        windows = []
        for c in suite:
            count = c.instructions * c.calls
            for b in range(c.burst):
                fields = next(records).split("\t")
                if (
                    len(fields) != 10
                    or fields[:4] != [str(trial), c.name, str(b), str(c.calls)]
                    or not all(v.isdecimal() for v in fields[4:])
                ):
                    raise ValueError(
                        f"{path}: expected round {trial}, {c.name}, burst {b}"
                    )
                start, ns, ticks, insns, enabled, running = map(int, fields[4:])
                if (
                    min(ns, ticks, running) <= 0
                    or enabled != running
                    or abs(insns - count) > 500
                ):
                    raise ValueError(
                        f"{path}: invalid counters at round {trial}, {c.name}, burst {b}: {insns} vs {count} instructions, {enabled}/{running} ns"
                    )
                windows.append((start, start + ns))
                samples[c.name].append((ticks, ns))
        for start, end in sorted(windows):
            if start < stop:
                raise ValueError(f"{path}: overlapping timings in round {trial}")
            stop = end

    def summarize(c: Batch) -> Timing:
        points = samples[c.name]
        ticks, ns = zip(*points, strict=True)
        return Timing(
            Fraction(median_low(ticks), c.calls),
            Fraction(median_low(ns), c.calls),
            Fraction(sum(t < 400 * c.calls for t in ticks), len(points)),
        )

    return {c.name: summarize(c) for c in suite}
