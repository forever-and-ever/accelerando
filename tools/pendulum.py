"""A predeclared period test on CNTVCT increments; no inferred hardware state."""

import cmath
import math
from dataclasses import dataclass
from itertools import chain
from random import Random
from statistics import median

from forge import QUARTER

PERIOD = 340000
HALF = 2 * QUARTER
HEADER = "first_ns\tsecond_ns\tscalar_ns"


@dataclass(frozen=True, slots=True)
class Row:
    stamp: int
    split: int
    paired: int
    scalar: int

    @property
    def state(self) -> int:
        if self.split * 330 < 8192 * 109:
            return -1
        if self.split * 330 >= 8192 * 130:
            return 1
        return 0


def decode(rows: list[str]) -> list[Row]:
    label, delta = rows[0].split("\t")
    if (
        label != "gap_ns"
        or not delta.isdecimal()
        or int(delta) < 50000000
        or rows[1] != HEADER
        or len(rows) != 2 + HALF * 2
    ):
        raise ValueError("incomplete time series")
    start = 0
    out = []
    for i, row in enumerate(rows[2:]):
        if i == HALF:
            start += int(delta)
        parts = row.split("\t")
        if not all(s.isdecimal() for s in parts):
            raise ValueError(f"invalid timestamp at {i}")
        a, b, s = map(int, parts)
        if not a or not b or bool(s) != (i % 4 == 3):
            raise ValueError(f"missing block at {i}")
        out.append(Row(start, a, b, s) if i < HALF else Row(start + a, b, a, s))
        start += a + b + s
    return out


def direction(times: list[int], period: int = PERIOD) -> complex:
    if not times:
        return 0j
    return sum(
        (cmath.rect(1, math.tau * (t % period) / period) for t in times), 0j
    ) / len(times)


def offset(t: float) -> float:
    return (t + PERIOD / 2) % PERIOD - PERIOD / 2


def angle(z: complex) -> float:
    return cmath.phase(z) * PERIOD / math.tau


@dataclass(frozen=True, slots=True)
class Contrast:
    size: int
    ratio: float | None

    def fits(self, scale: float, factor: float) -> bool:
        return (
            self.size >= 100
            and self.ratio is not None
            and scale / factor <= self.ratio <= scale * factor
        )

    def label(self) -> str:
        return f"{self.ratio:.4f}× (n={self.size})" if self.ratio is not None else "—"


@dataclass(frozen=True, slots=True)
class Clock:
    releases: int
    concentration: float
    null99: float
    peak_ns: int
    drift_ns: float | None
    engagements: int
    aligned: int
    store: Contrast
    scalar: Contrast

    def locked(self) -> bool:
        return self.releases >= 100 and self.concentration >= 0.90

    def label(self) -> str:
        drift = f"{self.drift_ns / 1000:+.2f} µs" if self.drift_ns is not None else "—"
        return (
            f"{self.releases} edges · R {self.concentration:.3f} · null99 {self.null99:.3f} "
            f"· peak {self.peak_ns / 1000:.3f} µs · gap {drift}"
            f"\n  engagements {self.aligned}/{self.engagements} · slow STR/STP {self.store.label()}"
            f" · scalar slow/fast {self.scalar.label()}"
        )


def score(rows: list[str]) -> Clock:
    series = decode(rows)
    states = [x.state for x in series]
    release: list[list[int]] = [[] for _ in range(4)]
    candidates: list[list[int]] = [[] for _ in range(4)]
    engage: list[int] = []
    ratios: list[float] = []
    markers: dict[int, list[int]] = {1: [], -1: []}
    for i, x in enumerate(series):
        q, j = divmod(i, QUARTER)
        if (
            j < 2
            or j + 1 == QUARTER
            or series[i + 1].stamp - series[i - 2].stamp > 40000
        ):
            continue
        candidates[q].append(x.stamp)
        if states[i - 2 : i + 2] == [1, 1, -1, -1]:
            release[q].append(x.stamp)
        if states[i - 2 : i + 2] == [-1, -1, 1, 1]:
            engage.append(x.stamp)
        # Neither member of the measured pair enters the classifier.
        label = states[i - 1]
        if label and label == states[i + 1]:
            if x.scalar:
                markers[label].append(x.scalar)
            if label == 1:
                ratios.append(x.split / x.paired)
    edges = list(chain.from_iterable(release))
    comb = direction(edges)
    rng = Random(340)
    null = sorted(
        abs(
            direction(
                [
                    x
                    for a, b in zip(candidates, release, strict=True)
                    for x in rng.sample(a, len(b))
                ]
            )
        )
        for _ in range(100)
    )
    peak = max(
        range(PERIOD - 250, PERIOD + 251), key=lambda p: abs(direction(edges, p))
    )
    before, after = (direction(release[i] + release[i + 1]) for i in (0, 2))
    drift = offset(angle(after) - angle(before)) if before and after else None
    aligned = sum(
        min(abs(offset(t - angle(comb) - phase)) for phase in (85000, 212500)) <= 5000
        for t in engage
    )
    size = min(len(v) for v in markers.values())
    return Clock(
        len(edges),
        abs(comb),
        null[98],
        peak,
        drift,
        len(engage),
        aligned,
        Contrast(len(ratios), median(ratios) if ratios else None),
        Contrast(size, median(markers[1]) / median(markers[-1]) if size else None),
    )
