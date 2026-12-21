"""Challenge the bandwidth premise directly; keep synthetic fills separate."""

import json
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

import ceiling
import crucible
import cycles
import pendulum
from clockwork import digest
from forge import DATA, QUARTER
from series import contents

TAGS = ("battery-a", "battery-b", "battery-c")
FEATURES = "sve\tsve2\tsme\tmops\tls64\tzva_bytes"
COLUMNS = "round\tname\tcalls\tstart\tns\tcycles\tinstructions\tenabled\trunning"
SERIES = "str_ns\tstp_ns\tidle_ns"
TRIALS = 6
PERIOD = 340002
FILL_BANDWIDTH = Fraction(3232, 100)


@dataclass(frozen=True, slots=True)
class Band:
    adds: int
    idle: float
    edges: int
    mode: int | None
    coherence: float
    slow_share: float


def dilution(lines: list[str]) -> list[Band]:
    if len(lines) != 4 * QUARTER:
        raise ValueError("missing dilution blocks")
    bands = []
    time = 0
    for q, chains in enumerate((0, 1, 2, 6)):
        prev = time
        samples = []
        for line in lines[QUARTER * q : QUARTER * (q + 1)]:
            items = line.split("\t")
            if not all(s.isdecimal() for s in items):
                raise ValueError("invalid dilution sample")
            a, b, c = map(int, items)
            if not a or not b or not c:
                raise ValueError("empty interval")
            samples.append(pendulum.Row(time, a, b, c))
            time += a + b + c
        states = [x.state for x in samples]
        begin, end = [], []
        for j, x in enumerate(samples[2:-1], start=2):
            if states[j - 2 : j + 2] == [-1, -1, 1, 1]:
                begin.append(x.stamp)
            if states[j - 2 : j + 2] == [1, 1, -1, -1]:
                end.append(x.stamp)
        z = pendulum.direction(end, PERIOD)
        phase = pendulum.angle(z) * PERIOD / pendulum.PERIOD
        histogram = Counter(round((t - phase) % PERIOD / 5000) * 5 for t in begin)
        mode = histogram.most_common(1)[0][0] if histogram and end else None
        bands.append(
            Band(
                chains,
                sum(x.scalar for x in samples) / (time - prev),
                len(begin),
                mode,
                abs(z),
                states.count(1) / len(states),
            )
        )
    return bands


@dataclass(frozen=True, slots=True)
class Launch:
    tag: str
    features: tuple[int, ...]
    fills: dict[str, Fraction]
    conversions: dict[str, Fraction]
    zero: Fraction | None
    bands: list[Band]

    def rival_gain(self) -> Fraction:
        us = self.conversions[ceiling.CONTROL[0]]
        return us / min(
            t for name, t in self.conversions.items() if name != ceiling.CONTROL[0]
        )

    def violations(self) -> list[str]:
        n = ceiling.CALLS
        return [
            name
            for name, t in self.conversions.items()
            if 25 * 510 * (n - 1) > 52 * t * n + 25 * 256
        ]

    def passed(self) -> bool:
        return (
            max(self.fills.values()) <= FILL_BANDWIDTH
            and not self.violations()
            and self.rival_gain() <= Fraction(11, 10)
            and self.zero is not None
            and self.zero >= Fraction(5, 4)
        )

    def report(self, *, table: bool = False) -> None:
        if table:
            print("fill\tbytes_per_cycle")
            for k, v in self.fills.items():
                print(f"{k}\t{v:.5f}")
            print("u32_64\tcycles")
            for k, v in self.conversions.items():
                print(f"{k}\t{v:.4f}")
        best = max(self.fills, key=self.fills.__getitem__)
        zero = f"{self.zero:.3f}×" if self.zero is not None else "unavailable"
        print(
            f"{self.tag} · max {best} {self.fills[best]:.4f} B/cycle · violations {len(self.violations())}/{len(self.conversions)} · best alternative {self.rival_gain():.4f}× · DC ZVA time {zero}"
        )
        print(
            "  "
            + ", ".join(
                f"{b.idle:.0%} idle: {b.edges} edges at {b.mode if b.mode is not None else '—'} µs"
                for b in self.bands
            )
        )


def read(tag: str, path: Path, *, recorded: bool) -> Launch:
    data = contents(path)
    head, bits, cols, *rows = data.decode("ascii").splitlines()
    if recorded:
        cycles.identity(path, data, len(rows) + 2)
    flags = bits.split("\t")
    if head != FEATURES or len(flags) != 6 or any(not v.isdecimal() for v in flags):
        raise ValueError(f"{tag}: invalid feature vector")
    info = tuple(map(int, flags))
    controls = [x for x in ceiling.panel() if x.kind != "zero" or info[-1] == 64]
    control = {x.name: x for x in controls}
    size = TRIALS * len(control)
    if (
        cols != COLUMNS
        or info[0] != 1
        or max(info[:5]) > 1
        or len(rows) <= size
        or rows[size] != SERIES
    ):
        raise ValueError(f"{tag}: wrong arm count or unsupported CPU")
    times: dict[str, list[int]] = {k: [] for k in control}
    last = 0
    for i, row in enumerate(rows[:size]):
        tour, name, *vals = row.split("\t")
        if name not in control or not all(x.isdecimal() for x in (tour, *vals)):
            raise ValueError(f"{tag}: bad arm")
        calls, start, ns, tick, ins, enabled, running = map(int, vals)
        if (
            calls != control[name].calls()
            or int(tour) != i // len(control)
            or int(tour) != len(times[name])
            or min(ns, tick, ins, running) <= 0
            or last > start
            or running != enabled
        ):
            raise ValueError(f"{tag}: bad row {i}")
        times[name].append(tick)
        last = start + ns

    def cost(k: str) -> Fraction:
        return Fraction(sum(times[k]), TRIALS * control[k].calls())

    return Launch(
        tag,
        info,
        {k: 8192 / cost(k) for k, c in control.items() if c.kind == "fill"},
        {k: cost(k) for k, c in control.items() if c.kind == "wide"},
        cost("clear") / cost(ceiling.CONTROL[1]) if "clear" in times else None,
        dilution(rows[size + 1 :]),
    )


def compare(seal: crucible.Seal, path: Path | None = None) -> list[Launch]:
    frozen = json.loads((DATA / "battery.json").read_text())
    if (
        ceiling.manifest(
            frozen["worker"], {s: digest(seal.bodies[s]) for s in ceiling.CONTROL}
        )
        != frozen
    ):
        raise ValueError("changed bandwidth experiment")
    if path is not None:
        return [read("external", path, recorded=False)]
    cycles.replicas(DATA, TAGS, frozen["worker"])
    return [read(t, DATA / (t + ".tsv.gz"), recorded=True) for t in TAGS]


def replay(seal: crucible.Seal) -> list[Launch]:
    trials = compare(seal)
    for trial in trials:
        last = trial.bands[-1]
        if (
            not trial.passed()
            or trial.features != (1, 1, 0, 0, 0, 64)
            or trial.rival_gain() <= 1
            or last.edges
            or last.slow_share < 0.80
            or trial.bands[0].mode != 70
            or trial.bands[1].mode != 170
        ):
            raise ValueError(f"{trial.tag}: changed ceiling or dilution results")
    return trials
