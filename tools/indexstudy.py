"""Score the shared-port prediction against matched indexed stores."""

import json
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from statistics import median_low

import indexbench
import lathe
from clockwork import digest
from paired import Time
from series import contents
from widen import PAIRS, Pair

HEADER = "round\tvariant\tcalls\tns\tcycles\tinstructions\tenabled\trunning"
CALLS = 4096
ROUNDS = 27
RUNS = ("split-a", "split-b", "split-c")
TIMING = Fraction(6, 5)
CONTRAST = Fraction(11, 10)
FORECAST = (
    {name: Fraction(256) for name in lathe.SYMBOLS}
    | {name: Fraction(513, 2) for name in lathe.CONTROLS}
    | {x.symbol: x.predicted() for x in indexbench.ARMS}
)
COUNTS = (
    {name: 770 for name in lathe.SYMBOLS}
    | {name: 708 for name in lathe.CONTROLS}
    | {x.symbol: 772 + 64 * x.j for x in indexbench.ARMS}
)


def factor(a: Fraction, b: Fraction) -> Fraction:
    return max(a / b, b / a)


@dataclass(frozen=True, slots=True)
class Run:
    name: str
    times: dict[str, Time]
    retired: dict[str, Fraction]

    def errors(self) -> dict[str, Fraction]:
        return {k: factor(self.times[k].cycles, p) for k, p in FORECAST.items()}

    def ratio(self, p: Pair, j: int) -> Fraction:
        prefix = p.tag
        return (
            self.times[f"{prefix}_scale{j}"].cycles
            / self.times[f"{prefix}_direct{j}"].cycles
        )

    def gain(self, p: Pair, roles: tuple[str, ...]) -> Time:
        return self.times[f"lathe_{p.tag}"].gain(
            self.times[f"{p.tag}_{role}"] for role in roles
        )

    def counts(self) -> set[str]:
        return {
            k
            for k, n in COUNTS.items()
            if abs(self.retired[k] / (n + 5) - 1) > Fraction(1, 50)
        }

    def misses(self) -> int:
        return sum(x > TIMING for x in self.errors().values())

    def failed(self) -> int:
        return sum(factor(self.ratio(p, 4), Fraction(3, 2)) > CONTRAST for p in PAIRS)

    def passed(self) -> bool:
        return self.misses() == self.failed() == 0 and not self.counts()

    def report(self, *, table: bool = False) -> None:
        errors = self.errors()
        print(
            f"{self.name} · timing >1.20× {self.misses()}/{len(errors)} · worst {max(errors.values()):.4f}× · "
            f"load contrast >1.10× {self.failed()}/12 · invoice misses {len(self.counts())}"
        )
        if table:
            print("variant\tcycles\twall_ns\tinstructions\tforecast\tfactor")
            for name, t in self.times.items():
                f = (
                    f"{FORECAST[name]:g}\t{errors[name]:.4f}"
                    if name in errors
                    else "-\t-"
                )
                print(
                    f"{name}\t{t.cycles:.2f}\t{t.ns:.2f}\t{self.retired[name]:.2f}\t{f}"
                )


def read(tag: str, path: Path) -> Run:
    data = contents(path).decode().splitlines()
    keys = indexbench.cells()
    if not data or data[0] != HEADER or len(data) != 1 + ROUNDS * len(keys):
        raise ValueError(f"{tag}: incomplete Zen 2 study")
    samples: dict[str, list[tuple[int, int]]] = {k: [] for k in keys}
    instructions: dict[str, list[int]] = {k: [] for k in keys}
    for i, row in enumerate(data[1:]):
        rep, name, *fields = row.split("\t")
        if (
            name not in keys
            or len(fields) != 6
            or not all(x.isdecimal() for x in [rep, *fields])
        ):
            raise ValueError(f"{tag}: unknown arm or invalid field at {i}")
        calls, ns, ticks, ins, enabled, running = map(int, fields)
        if (
            int(rep) != i // len(keys)
            or len(samples[name]) != int(rep)
            or calls != CALLS
            or min(ns, ticks, ins, running) <= 0
            or enabled != running
        ):
            raise ValueError(f"{tag}: round, PMU or call count mismatch at {i}")
        samples[name].append((ticks, ns))
        instructions[name].append(ins)
    return Run(
        tag,
        {k: Time.per_call(xs, CALLS) for k, xs in samples.items()},
        {k: Fraction(median_low(xs), CALLS) for k, xs in instructions.items()},
    )


def compare(seal: lathe.Seal, path: Path | None = None) -> list[Run]:
    worker = indexbench.audit(seal)
    if path is not None:
        return [read("external", path)]
    manifest = json.loads((lathe.DATA / "runs.json").read_bytes())
    files = {k: lathe.DATA / (k + ".tsv.gz") for k in RUNS}
    if (
        manifest["worker"] != worker
        or manifest["samples"] != {k: digest(contents(f)) for k, f in files.items()}
        or len(set(manifest["samples"].values())) != len(RUNS)
    ):
        raise ValueError("changed or duplicated Zen 2 trial")
    return [read(k, f) for k, f in files.items()]


def replay(seal: lathe.Seal) -> list[Run]:
    runs = compare(seal)
    for trial in runs:
        miss = {
            p.tag for p in PAIRS if factor(trial.ratio(p, 4), Fraction(3, 2)) > CONTRAST
        }
        if miss != {"i16_64"} or trial.misses() or trial.counts():
            raise ValueError(f"{trial.name}: shared-port results changed")
    return runs
