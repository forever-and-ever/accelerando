"""Cross-predict all generated bodies. Count linked placements, not unique byte strings."""

from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from statistics import mean

import callers
import cascade
import cycles
import wordbench as bench

LAUNCHES = ("spray-a", "spray-b", "spray-c")
WORKER = "ddf49ef57e497c123c24d521dd65414932aed98d2c9930d0e2b3d77791bc235f"


@dataclass(frozen=True, slots=True)
class Row:
    launch: str
    case: bench.Case
    actual: callers.Timing
    times: dict[str, int]
    split: bool

    def prediction(self, profile: str) -> cycles.Comparison:
        return cycles.Comparison(
            self.launch,
            str(self.case.offset),
            self.case.symbol,
            Fraction(self.times[profile]),
            self.actual.cycles,
        )


@dataclass(frozen=True, slots=True)
class Study:
    rows: list[Row]

    def predictions(self, p: str) -> cycles.Score:
        return cycles.Score(f"relay-v1/{p}", [r.prediction(p) for r in self.rows])

    def passes(self) -> bool:
        return any(not self.predictions(p).misses for p in cascade.PROFILES)

    def report(self, *, table: bool) -> None:
        if table:
            print("launch\tcase\tcrosses\tcycles\tns\t" + "\t".join(cascade.PROFILES))
            for r in self.rows:
                print(
                    r.launch,
                    r.case.name,
                    int(r.split),
                    f"{r.actual.cycles:.4f}",
                    f"{r.actual.ns:.4f}",
                    *(r.times[p] for p in cascade.PROFILES),
                    sep="\t",
                )
        print("Load profile · absolute error in cycles · cases over 1.20× · worst")
        for name, rows in (
            ("all", self.rows),
            ("aligned", [r for r in self.rows if not r.case.offset % 16]),
            ("within line", [r for r in self.rows if not r.split]),
            ("crosses", [r for r in self.rows if r.split]),
        ):
            for profile in cascade.PROFILES:
                data = [r.prediction(profile) for r in rows]
                score = cycles.Score(profile, data)
                mae = mean(abs(t.prediction - t.observed) for t in data)
                print(
                    f"{name:11} {profile:5} {mae:.4f}  {score.misses}/{len(rows)}  "
                    f"{score.worst.error:.4f}×  {score.worst.label}"
                )


def compare(seal: cascade.Seal, samples: Path | None = None) -> Study:
    cells = cascade.cells()
    batches = bench.batches(seal.bodies, cells)
    if samples:
        data = {samples.name: callers.read(batches, samples)}
    else:
        cycles.replicas(cascade.DATA, LAUNCHES, WORKER)
        data = {
            n: callers.read(batches, cascade.DATA / f"{n}.tsv.gz", recorded=True)
            for n in LAUNCHES
        }
    rows = []
    for launch, costs in data.items():
        for c in cells:
            result = seal.result["cases"][c.symbol]
            crosses = any(
                step["form"] == "pair" and (c.offset + 8 * step["words"][0]) % 64 == 56
                for step in result["schedule"]["steps"]
            )
            rows.append(Row(launch, c, costs[c.name], result["forecasts"], crosses))
    return Study(rows)


def replay(seal: cascade.Seal) -> Study:
    study = compare(seal)
    if (
        len(study.rows) != 2304
        or sum(r.split for r in study.rows) != 870
        or sum(len(set(r.times.values())) > 1 for r in study.rows) != 864
        or [study.predictions(p).misses for p in cascade.PROFILES] != [1587, 1684, 1882]
    ):
        raise ValueError("load profile experiment did not reproduce")
    return study
