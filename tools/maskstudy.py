"""Compare the gross caller to the service floor and to five fixed C baselines."""

from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

import callers
import cycles
import dense
import maskbench as bench
from callers import Batch, Timing

LAUNCHES = ("dense-a", "dense-b", "dense-c")
WORKER = "a0394c733f6722970f3d78aff00b78be3c308066c3787abcd774173dbaf3d1f7"


def read(seal: dense.Seal, path: Path, *, recorded: bool = False) -> dict[str, Timing]:
    costs = {name: fn.retired for name, fn in bench.roster(seal).items()}
    cases = [
        Batch(c.name, c.calls, costs[c.symbol] + c.overhead, c.burst)
        for c in bench.trials()
    ]
    return callers.read(cases, path, recorded=recorded)


@dataclass(frozen=True, slots=True)
class Row:
    launch: str
    layout: str
    op: str
    timings: dict[str, Timing]
    floor: Fraction

    @property
    def ours(self) -> Timing:
        return self.timings["mask"]

    @property
    def gap(self) -> Fraction:
        return self.ours.cycles / self.floor

    @property
    def crossing(self) -> bool:
        return bench.LAYOUTS[self.layout][0] % 32 != 0

    @property
    def best(self) -> str:
        return min(bench.CONTROL, key=lambda method: self.timings[method].cycles)

    def ratio(self, method: str) -> Fraction:
        return self.timings[method].cycles / self.ours.cycles


@dataclass(frozen=True, slots=True)
class Study:
    floor: Fraction
    launches: dict[str, dict[str, Timing]]

    def row(self, name: str, layout: str, op: str) -> Row:
        launches = self.launches[name]
        return Row(
            name,
            layout,
            op,
            {m: launches[f"{layout}_{op}_{m}"] for m in bench.METHODS},
            self.floor,
        )

    def hot(self) -> list[Row]:
        return [
            self.row(name, layout, op)
            for name in self.launches
            for layout in bench.LAYOUTS
            for op in dense.OPS
        ]

    def forecast(self) -> cycles.Score:
        return cycles.Score(
            "weave-v1/gross",
            [
                cycles.Comparison(r.launch, r.layout, r.op, r.floor, r.ours.cycles)
                for r in self.hot()
            ],
        )

    def tests(self) -> dict[str, bool]:
        primary = [self.row(name, "page", "xor") for name in self.launches]
        return {
            "page XOR ≥1.10× plain (cycles and ns)": all(
                min(r.ratio("plain"), r.timings["plain"].ns / r.ours.ns)
                >= Fraction(11, 10)
                for r in primary
            ),
            "line-contained ≥1.05× fastest control": all(
                r.ratio(r.best) >= Fraction(21, 20)
                for r in self.hot()
                if not r.crossing
            ),
            "page XOR ≤1.10× model": all(r.gap <= Fraction(11, 10) for r in primary),
            "no sub-floor observation": all(r.gap >= 1 for r in self.hot()),
            "all gross medians within 1.20× model": not self.forecast().misses,
        }

    def report(self, *, table: bool) -> None:
        if table:
            print(
                "launch\tlayout\top\tcycles\tns\tfloor ratio\tplain/ours\twords/ours\tbest\tbest/ours"
            )
            for r in self.hot():
                print(
                    f"{r.launch}\t{r.layout}\t{r.op}\t{r.ours.cycles:.4f}\t{r.ours.ns:.4f}\t{r.gap:.4f}\t{r.ratio('plain'):.4f}\t{r.ratio('words'):.4f}\t{r.best}\t{r.ratio(r.best):.4f}"
                )
        for name, timings in self.launches.items():
            r = self.row(name, "page", "xor")
            print(
                f"{name} page XOR: {r.ours.cycles:.3f} cycles, {r.ours.ns:.3f} ns; {r.ratio('plain'):.3f}× plain, {r.ratio(r.best):.3f}× {r.best} (fastest control); short batches under 400: {timings['pulse_xor_mask'].under400:.1%}"
            )
        for cross in (False, True):
            group = [r for r in self.hot() if r.crossing == cross]
            wins = [r.ratio(r.best) for r in group]
            gaps = [r.gap for r in group]
            print(
                f"{'crossing' if cross else 'contained'}: {sum(x > 1 for x in wins)}/{len(wins)} ahead of all controls; {min(wins):.3f}–{max(wins):.3f}× fastest control, {min(gaps):.3f}–{max(gaps):.3f}× model"
            )
        score = self.forecast()
        print(
            f"gross caller: {score.misses}/{len(score.rows)} above 1.20×; worst {score.worst.error:.4f}× ({score.worst.label})"
        )
        for name, yes in self.tests().items():
            print("PASS" if yes else "FAIL", name)


def compare(seal: dense.Seal, samples: Path | None = None) -> Study:
    seal.replay()
    if samples:
        return Study(seal.interval, {samples.name: read(seal, samples)})
    cycles.replicas(dense.DATA, LAUNCHES, WORKER)
    return Study(
        seal.interval,
        {n: read(seal, dense.DATA / f"{n}.tsv.gz", recorded=True) for n in LAUNCHES},
    )


def replay(seal: dense.Seal) -> Study:
    """The deliberate counterexamples count as successful evidence replay."""
    results = compare(seal)
    contained = [r for r in results.hot() if not r.crossing]
    wins = sum(r.ratio(r.best) > 1 for r in contained)
    if (
        (len(contained), wins, results.forecast().misses) != (72, 26, 96)
        or not all(r.ratio("plain") > 1 and r.ratio("words") > 1 for r in contained)
        or not all(r.ratio("plain") < 1 for r in results.hot() if r.crossing)
        or not all(r.ratio(r.best) > 1 for r in contained if r.layout == "page")
        or list(results.tests().values()) != [True, False, False, True, False]
    ):
        raise ValueError("dense caller trials did not reproduce")
    return results
