"""Keep selection, replication and out-of-sample timing accuracy separate."""

from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

import callers
import cycles
import turn
import turnbench
import wordbench
from wordstudy import Row

LAUNCHES = ("pendulum-a", "pendulum-b", "pendulum-c")
WORKER = "477fa167638847e09c19e4a3b540395264767d29d31d52804dadc5e51337dd80"


def mode(r: Row) -> str:
    if r.group != "primary":
        return r.group
    return "split" if r.case.offset % 16 else "aligned"


@dataclass(frozen=True, slots=True)
class Study:
    rows: list[Row]
    repeat: dict[str, cycles.Score]
    blind: dict[str, cycles.Score]

    def cohort(self, name: str) -> list[Row]:
        return [r for r in self.rows if mode(r) == name]

    def ratios(self, group: str, other: str) -> list[Fraction]:
        return [r.speedup(other, turnbench.PRIME) for r in self.cohort(group)]

    def intervention(self) -> bool:
        return all(min(self.ratios("aligned", m)) > 1 for m in turnbench.CONTROLS)

    def passes(self) -> bool:
        return self.intervention() and not self.blind[turn.ROTOR].misses

    def report(self, *, table: bool) -> None:
        if table:
            print(
                "launch\toperation\tmode\toffset\t"
                + "\t".join(
                    f"{m}.{field}"
                    for m in turnbench.METHODS
                    for field in ("cycles", "ns")
                )
            )
            for r in self.rows:
                print(
                    r.launch,
                    r.key,
                    mode(r),
                    r.case.offset,
                    *(
                        f"{r.measured[m].cycles:.4f}\t{r.measured[m].ns:.4f}"
                        for m in turnbench.METHODS
                    ),
                    sep="\t",
                )
        for label in ("aligned", "split", "mixed", "independent"):
            print(
                f"{label}: Prime wins out of {len(self.cohort(label))}, both cycles and ns"
            )
            for method in turnbench.METHODS:
                if method == turnbench.PRIME:
                    continue
                ratios = self.ratios(label, method)
                print(
                    f"  {method:20} {sum(v > 1 for v in ratios):3}  {min(ratios):.4f}–{max(ratios):.4f}×"
                )
        print("Repeatability · six pilot-selected bodies per operation")
        for score in self.repeat.values():
            score.report()
        print("Blind prediction · aligned pairs, FIFO and random contraction")
        for score in self.blind.values():
            score.report(table)
        print("Load intervention:", "passed" if self.intervention() else "failed")


def compare(
    seal: turn.Seal, panel: turnbench.Panel, samples: Path | None = None
) -> Study:
    seal.replay()
    batches = wordbench.batches(panel.bodies, panel.cells)
    if not samples:
        cycles.replicas(turn.DATA, LAUNCHES, WORKER)
    paths = [samples] if samples else [turn.DATA / f"{n}.tsv.gz" for n in LAUNCHES]
    rows = []
    repeat = {law: cycles.Score(law, []) for law in (turn.ROTOR, turn.DIRECT)}
    blind = {model: cycles.Score(model, []) for model in turnbench.CLOCKS}
    for path in paths:
        launch = path.name.split(".")[0]
        values = callers.read(batches, path, recorded=samples is None)
        for c in panel.cells:
            if c.method == turnbench.PRIME:
                row = Row(
                    launch,
                    c,
                    {
                        m: values[
                            wordbench.Case(
                                c.op, c.words, c.offset, c.independent, m
                            ).name
                        ]
                        for m in turnbench.METHODS
                    },
                )
                rows.append(row)
                if mode(row) == "aligned":
                    for method in turn.POINTS:
                        key = turn.symbol(method, c.op)
                        data = seal.result["schedules"][key]
                        y = row.measured[f"accelerando_{method}"].cycles
                        for model, score in repeat.items():
                            x = max(
                                p["schedule"]["ticks"] for p in data[model]["phases"]
                            )
                            score.rows.append(
                                cycles.Comparison(
                                    launch,
                                    f"{row.key}/{c.offset}",
                                    method,
                                    Fraction(x),
                                    y,
                                )
                            )
            elif c.name in panel.blind:
                for model, series in panel.blind[c.name].items():
                    blind[model].rows.append(
                        cycles.Comparison(
                            launch,
                            f"{c.op}{c.words}",
                            c.method,
                            Fraction(max(series)),
                            values[c.name].cycles,
                        )
                    )
    return Study(rows, repeat, blind)


def replay(tmp: Path, seal: turn.Seal) -> Study:
    """Check the frozen outcome, including every failed intervention."""
    experiment = turnbench.panel(tmp, seal)
    experiment.worker(tmp)
    study = compare(seal, experiment)
    counts = tuple(
        sum(v > 1 for v in study.ratios("aligned", name)) for name in turnbench.CONTROLS
    )
    if (
        len(study.cohort("aligned")) != 24
        or counts != (23, 20, 21, 24, 24, 24, 24)
        or any(v >= 1 for v in study.ratios("independent", "plain"))
        or tuple((len(r.rows), r.misses) for r in study.blind.values())
        != ((600, 0), (600, 0), (600, 61), (600, 6))
        or tuple((len(r.rows), r.misses) for r in study.repeat.values())
        != ((144, 0), (144, 25))
        or study.passes()
    ):
        raise ValueError("Turn validation outcome changed")
    return study
