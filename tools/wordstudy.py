"""Which clock and compiler comparisons transfer across scalar return chains?"""

from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

import callers
import cycles
import fold
import wordbench as bench
from callers import Timing

LAUNCHES = ("relay-a", "relay-b", "relay-c")
WORKER = "dd65c9549cccbd059fa99f5cd085b070fd6a373c233fd734887afdfd070cbd81"
MODELED = ("accelerando", "pair", "split", "scalar")


@dataclass(frozen=True, slots=True)
class Row:
    launch: str
    case: bench.Case
    measured: dict[str, Timing]

    def speedup(self, method: str, reference: str = "accelerando") -> Fraction:
        a = self.measured[method]
        b = self.measured[reference]
        return min(a.cycles / b.cycles, a.ns / b.ns)

    @property
    def group(self) -> str:
        if self.case.independent:
            return "independent"
        return "mixed" if self.case.offset == 64 else "primary"

    @property
    def key(self) -> str:
        return f"{self.case.op}{self.case.words}"


@dataclass(frozen=True, slots=True)
class Study:
    expected: dict[str, dict[str, int]]
    rows: list[Row]

    def cohort(self, group: str) -> list[Row]:
        return [r for r in self.rows if r.group == group]

    def forecast(self, method: str = "accelerando") -> cycles.Score:
        samples = []
        for r in self.cohort("primary"):
            mode = method
            if mode == "accelerando":
                mode = "even" if r.case.offset % 16 == 0 else "odd"
            predicted = Fraction(self.expected[r.key][mode])
            samples.append(
                cycles.Comparison(
                    r.launch,
                    str(r.case.offset),
                    r.key,
                    predicted,
                    r.measured[method].cycles,
                )
            )
        return cycles.Score(f"relay-v1/{method}", samples)

    def passes(self) -> bool:
        return not self.forecast().misses and all(
            r.speedup("plain") >= Fraction(13, 10)
            and r.speedup("scalar") >= Fraction(11, 10)
            for r in self.cohort("primary")
        )

    def report(self, *, table: bool) -> None:
        if table:
            print("launch\tcase\tmode\toffset\tns\t" + "\t".join(bench.METHODS))
            for r in self.rows:
                values = "\t".join(f"{r.measured[k].cycles:.3f}" for k in bench.METHODS)
                print(
                    f"{r.launch}\t{r.key}\t{r.group}\t{r.case.offset}\t"
                    f"{r.measured['accelerando'].ns:.3f}\t{values}"
                )
        for m in MODELED:
            score = self.forecast(m)
            print(
                f"{score.profile}: {score.misses}/{len(score.rows)} over 1.20×; "
                f"worst {score.worst.error:.4f}× {score.worst.label}"
            )
        print("Rate ratio, lesser of cycles and elapsed time:")
        for group in ("primary", "mixed", "independent"):
            cohort = self.cohort(group)
            for method in bench.CONTROLS:
                values = [r.speedup(method) for r in cohort]
                wins = sum(x > 1 for x in values)
                print(
                    f"  {group} / {method}: {min(values):.3f}–{max(values):.3f}×, "
                    f"won {wins}/{len(values)}"
                )
        print("Primary thresholds:", "passed" if self.passes() else "missed")


def compare(seal: fold.Seal, samples: Path | None = None) -> Study:
    seal.replay()
    batches = bench.batches(seal.bodies)
    if samples:
        data = {samples.name: callers.read(batches, samples)}
    else:
        cycles.replicas(bench.DATA, LAUNCHES, WORKER)
        data = {
            n: callers.read(batches, bench.DATA / f"{n}.tsv.gz", recorded=True)
            for n in LAUNCHES
        }
    rows = [
        Row(
            name,
            c,
            {
                method: launch[
                    bench.Case(c.op, c.words, c.offset, c.independent, method).name
                ]
                for method in bench.METHODS
            },
        )
        for name, launch in data.items()
        for c in bench.suite()
        if c.method == "accelerando"
    ]
    return Study(seal.predictions(), rows)


def replay(seal: fold.Seal) -> Study:
    study = compare(seal)
    primary = study.cohort("primary")
    if (
        len(primary) != 144
        or [study.forecast(m).misses for m in MODELED] != [3, 96, 39, 42]
        or not all(r.speedup("plain") >= Fraction(13, 10) for r in primary)
        or sum(r.speedup("scalar") < Fraction(11, 10) for r in primary) != 15
        or not all(r.speedup("scalar") > 1 for r in primary)
        or not all(
            r.speedup(m) > 1 for r in study.cohort("mixed") for m in bench.CONTROLS
        )
        or not all(r.speedup("plain") < 1 for r in study.cohort("independent"))
    ):
        raise ValueError("word-fold trials did not reproduce")
    return study
