"""Compare the two model choices on the same ring, with whole-call controls."""

from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

import callers
import cycles
import hedge
import wordbench as bench
from wordstudy import Row

LAUNCHES = ("contest-a", "contest-b", "contest-c")
WORKER = "347d452097c21276dda55fac540387f3592b5c8acb4689acb58ba184c34ad8db"


def winner(row: Row) -> str:
    if row.speedup("accelerando_brace", "accelerando_rake") > 1:
        return "rake"
    if row.speedup("accelerando_rake", "accelerando_brace") > 1:
        return "brace"
    return "mixed"


@dataclass(frozen=True, slots=True)
class Study:
    rows: list[Row]

    def cohort(self, group: str) -> list[Row]:
        return [r for r in self.rows if r.group == group]

    def forecast(self, clock: str) -> cycles.Score:
        return cycles.Score(
            clock,
            [
                cycles.Comparison(
                    r.launch,
                    f"{r.case.op}/{r.case.offset}",
                    name,
                    Fraction(point[hedge.CLOCKS.index(clock)]),
                    r.measured[f"accelerando_{name}"].cycles,
                )
                for r in self.cohort("primary")
                for name, point in hedge.POINTS.items()
            ],
        )

    def passes(self) -> bool:
        return any(
            not self.forecast(clock).misses
            and all(winner(r) == name for r in self.cohort("primary"))
            for clock, name in zip(hedge.CLOCKS, hedge.POINTS, strict=True)
        )

    def report(self, *, table: bool) -> None:
        if table:
            print(
                "launch\tcase\tmode\toffset\twinner\t"
                + "\t".join(
                    f"{m}.{field}" for m in hedge.METHODS for field in ("cycles", "ns")
                )
            )
            for r in self.rows:
                print(
                    r.launch,
                    r.key,
                    r.group,
                    r.case.offset,
                    winner(r),
                    *(
                        f"{r.measured[m].cycles:.4f}\t{r.measured[m].ns:.4f}"
                        for m in hedge.METHODS
                    ),
                    sep="\t",
                )
        for clock in hedge.CLOCKS:
            self.forecast(clock).report()
        for group in ("primary", "mixed", "independent"):
            rows = self.cohort(group)
            if not rows:
                raise ValueError("no samples for " + group)
            print(group, len(rows), "comparisons: strict wins in cycles and ns")
            for name in hedge.POINTS:
                wins = sum(winner(r) == name for r in rows)
                rates = []
                for control in ("accelerando", "plain", "scalar", "pair"):
                    values = [r.speedup(control, f"accelerando_{name}") for r in rows]
                    rates.append(
                        f"{control} {sum(v > 1 for v in values)}/{len(rows)} ({min(values):.3f}–{max(values):.3f}×)"
                    )
                print(f"{name} {wins} · " + " · ".join(rates))


def compare(seal: hedge.Seal, samples: Path | None = None) -> Study:
    seal.replay()
    cases = hedge.cases()
    batches = bench.batches(seal.bodies, cases)
    if samples:
        launches = {samples.name: callers.read(batches, samples)}
    else:
        cycles.replicas(hedge.DATA, LAUNCHES, WORKER)
        launches = {
            n: callers.read(batches, hedge.DATA / f"{n}.tsv.gz", recorded=True)
            for n in LAUNCHES
        }
    return Study(
        [
            Row(
                label,
                c,
                {
                    method: times[
                        bench.Case(c.op, c.words, c.offset, c.independent, method).name
                    ]
                    for method in hedge.METHODS
                },
            )
            for label, times in launches.items()
            for c in cases
            if c.method == "accelerando"
        ]
    )


def replay(seal: hedge.Seal) -> Study:
    study = compare(seal)
    primary = study.cohort("primary")
    if (
        len(primary) != 48
        or [sum(winner(r) == n for r in primary) for n in hedge.POINTS] != [38, 6]
        or [study.forecast(k).misses for k in hedge.CLOCKS] != [35, 0]
        or not all(
            r.speedup("plain", f"accelerando_{name}") > 1
            for name in hedge.POINTS
            for r in primary
        )
        or not all(
            r.speedup("plain", f"accelerando_{name}") < 1
            for name in hedge.POINTS
            for r in study.cohort("independent")
        )
    ):
        raise ValueError("the two-clock comparison did not reproduce")
    return study
