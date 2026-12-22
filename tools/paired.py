"""Per-launch comparisons. The fastest control may vary by metric and cell."""

from collections.abc import Iterable
from dataclasses import dataclass
from fractions import Fraction
from statistics import median, median_low


@dataclass(frozen=True, slots=True)
class Time:
    cycles: Fraction
    ns: Fraction

    @classmethod
    def per_call(cls, samples: list[tuple[int, int]], calls: int) -> Time:
        ticks, ns = zip(*samples, strict=True)
        return cls(Fraction(median_low(ticks), calls), Fraction(median_low(ns), calls))

    def gain(self, controls: Iterable[Time]) -> Time:
        others = tuple(controls)
        return Time(
            min(x.cycles for x in others) / self.cycles,
            min(x.ns for x in others) / self.ns,
        )


@dataclass(frozen=True, slots=True)
class Gate:
    launch: str
    task: str
    size: int
    ratio: Time
    count: int
    wins: int
    minimum: int

    def passed(self) -> bool:
        return min(self.ratio.cycles, self.ratio.ns) * 100 >= self.minimum

    @classmethod
    def score(
        cls, launch: str, task: str, size: int, gains: list[Time], threshold: int
    ) -> Gate:
        ratio = Time(median(x.cycles for x in gains), median(x.ns for x in gains))
        wins = sum(min(x.cycles, x.ns) > 1 for x in gains)
        return cls(launch, task, size, ratio, len(gains), wins, threshold)
