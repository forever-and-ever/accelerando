"""Score the preselected mask and expose the complete arm matrix."""

from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

import callers
import cycles
import dense
import hotbench as bench
from callers import Timing

LAUNCHES = ("landing-a", "landing-b", "landing-c")
WORKER = "2c7a02e369a031ec9a21feeacd8520ace8e0ee8239fc2edc99064096e1819de8"


@dataclass(frozen=True, slots=True)
class Row:
    launch: str
    layout: str
    op: str
    timings: dict[str, Timing]

    def cost(self, method: str) -> Fraction:
        return self.timings[method].cycles

    @property
    def ours(self) -> Timing:
        return self.timings["hot"]

    def beats(self, methods: tuple[str, ...], threshold: Fraction) -> bool:
        return all(
            min(self.cost(m) / self.ours.cycles, self.timings[m].ns / self.ours.ns)
            >= threshold
            for m in methods
        )

    @property
    def closest(self) -> str:
        return min(bench.CONTROLS, key=self.cost)

    def relative(self, method: str) -> Fraction:
        return self.cost(method) / self.ours.cycles


@dataclass(frozen=True, slots=True)
class Study:
    floor: Fraction
    launches: dict[str, dict[str, Timing]]

    def rows(self) -> list[Row]:
        return [
            Row(
                name,
                c.layout,
                c.op,
                {m: timings[f"{c.layout}_{c.op}_{m}"] for m in bench.METHODS},
            )
            for name, timings in self.launches.items()
            for c in bench.suite()
            if c.method == "hot"
        ]

    def primary(self) -> list[Row]:
        return [r for r in self.rows() if r.layout in bench.PHASES]

    def forecast(self) -> cycles.Score:
        return cycles.Score(
            "weave-v1/selector",
            [
                cycles.Comparison(r.launch, r.layout, r.op, self.floor, r.ours.cycles)
                for r in self.primary()
            ],
        )

    def fixed(self) -> dict[tuple[str, str], Fraction]:
        rows = self.primary()
        result = {}
        for name in self.launches:
            for op in dense.OPS:
                group = [r for r in rows if r.op == op and r.launch == name]

                totals = {
                    m: sum((r.cost(m) for r in group), Fraction(0))
                    for m in ("hot", *bench.ARMS)
                }
                result[name, op] = min(totals[m] for m in bench.ARMS) / totals["hot"]
        return result

    def tests(self) -> dict[str, bool]:
        primary = self.primary()
        return {
            "≥1.10× plain (cycles and ns)": all(
                r.beats(("plain",), Fraction(11, 10)) for r in primary
            ),
            "≥1.05× all six C loops (cycles and ns)": all(
                r.beats(bench.CONTROLS, Fraction(21, 20)) for r in primary
            ),
            "faster than every fixed arm across four phases": all(
                x > 1 for x in self.fixed().values()
            ),
            "within 1.20× model": not self.forecast().misses,
        }

    def report(self, *, table: bool) -> None:
        if table:
            print("launch\tlayout\top\tns\t" + "\t".join(bench.METHODS))
            for r in self.rows():
                ticks = "\t".join(f"{r.cost(m):.3f}" for m in bench.METHODS)
                print(f"{r.launch}\t{r.layout}\t{r.op}\t{r.ours.ns:.3f}\t{ticks}")
        for name in self.launches:
            cases = [r for r in self.primary() if r.launch == name]
            gross = [c.ours.cycles for c in cases]
            worst = min(r.relative(r.closest) for r in cases)
            fixed = min(v for (k, _), v in self.fixed().items() if k == name)
            print(
                f"{name}: {min(gross):.2f}–{max(gross):.2f} cycles; worst vs fastest C {worst:.3f}×, vs best fixed arm (sum) {fixed:.3f}×"
            )
        for layout in ("swap", "off", "shuffle"):
            group = [r for r in self.rows() if r.layout.startswith(layout)]
            wins = sum(r.relative(r.closest) > 1 for r in group)
            print(f"{layout}: beat fastest C on {wins}/{len(group)} cycle medians")
        print(f"Model: {self.forecast().misses}/{len(self.primary())} misses")
        for name, passed in self.tests().items():
            print("PASS" if passed else "FAIL", name)


def compare(seal: dense.Seal, samples: Path | None = None) -> Study:
    cases = bench.batches(bench.roster(seal))
    if samples:
        return Study(seal.interval, {samples.name: callers.read(cases, samples)})
    cycles.replicas(bench.DATA, LAUNCHES, WORKER)
    return Study(
        seal.interval,
        {
            n: callers.read(cases, bench.DATA / f"{n}.tsv.gz", recorded=True)
            for n in LAUNCHES
        },
    )


def replay(seal: dense.Seal) -> Study:
    study = compare(seal)
    controls = {
        group: [r for r in study.rows() if r.layout.startswith(group)]
        for group in ("swap", "off", "shuffle")
    }
    selected = sum(
        r.cost(bench.ARMS[int(r.layout[1])]) == min(map(r.cost, bench.ARMS))
        for r in study.primary()
    )
    if (
        len(study.primary()) != 48
        or study.forecast().misses != 48
        or list(study.tests().values()) != [True, True, True, False]
        or selected != 44
        or any(len(rs) != 12 for rs in controls.values())
        or not all(
            r.relative(r.closest) > 1 for g in ("swap", "shuffle") for r in controls[g]
        )
        or not all(r.relative(r.closest) < 1 for r in controls["off"])
    ):
        raise ValueError("selector trial results did not reproduce")
    return study
