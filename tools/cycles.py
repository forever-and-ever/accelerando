"""Exact scoring of four-copy loops; reject a broken launch as one unit."""

import json
import re
from collections.abc import Iterator
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from statistics import median_low

import banks
import bitmap
import rate
from clockwork import DATA, Seal, digest
from series import ROUNDS, contents

TRIPS = 32768
HEADER = "round\tvariant\tgroups\tcycles\tinstructions\tns\tenabled\trunning"
CALIBRATION = {
    "pilot": "pilot-b",
    "layout": "layout-a",
    "banks": "bank-a",
    "spans": "span-a",
    "pairs": "duo-a",
    "rotation": "rotation-a",
}
TRIAL = ("holdout-a", "holdout-b")
type Roster = dict[str, tuple[int, int]]
type Timings = dict[str, Fraction]


def experiments(cohort: str) -> Iterator[tuple[str, int, list[str]]]:
    match cohort:
        case "pilot" | "layout":
            return rate.experiments(cohort == "pilot")
        case "banks":
            return banks.probes()
        case "spans":
            return banks.runs()
        case "pairs":
            return banks.paired()
        case "rotation":
            return banks.rotate()
        case _:
            raise ValueError(f"unknown calibration set: {cohort}")


def identity(path: Path, data: bytes, rows: int) -> None:
    meta = json.loads(path.with_suffix("").with_suffix(".metadata.json").read_text())
    if (
        meta["instance"] != "c9g.medium"
        or not meta["cpu"].startswith("0x41,0xd84,1, ")
        or not meta["cpu"].endswith(" 16")
        or meta["rows"] != rows
        or meta["samples_sha256"] != digest(data)
        or not re.fullmatch("[0-9a-f]{64}", meta["sha256"])
    ):
        raise ValueError(f"{path}: wrong CPU, sample digest or launch identity")


def read(path: Path, cases: Roster, *, recorded: bool = False) -> Timings:
    data = contents(path)
    header, *rows = data.decode("ascii").splitlines()
    if recorded:
        identity(path, data, len(rows))
    if header != HEADER or len(rows) != ROUNDS * len(cases):
        raise ValueError(f"{path}: wrong header or cohort size")
    samples: dict[str, list[int]] = {n: [] for n in cases}
    for row in rows:
        trial, name, *fields = row.split("\t")
        if name not in samples or not all(s.isdecimal() for s in [trial, *fields]):
            raise ValueError(f"{path}: invalid sample")
        unroll, retired = cases[name]
        groups, cycles, instructions, ns, enabled, running = map(int, fields)
        if (
            int(trial) != len(samples[name])
            or groups != TRIPS * unroll
            or min(cycles, ns, running) <= 0
            or enabled != running
            or abs(instructions - TRIPS * retired) > 500
        ):
            raise ValueError(f"{path}: invalid count at {name} round {trial}")
        samples[name].append(cycles)
    if any(len(v) != ROUNDS for v in samples.values()):
        raise ValueError(f"{path}: missing rounds")
    return {k: Fraction(median_low(v), TRIPS * cases[k][0]) for k, v in samples.items()}


def calibration() -> dict[str, Timings]:
    observed = {}
    for name, label in CALIBRATION.items():
        suffix = ".tsv" if name in ("pilot", "layout") else ".tsv.gz"
        roster = {symbol: (n, len(body) + 2) for symbol, n, body in experiments(name)}
        observed[name] = read(DATA / (label + suffix), roster, recorded=True)
    return observed


def replicas(base: Path, labels: tuple[str, ...], worker: str | None = None) -> None:
    records = [
        json.loads((base / (tag + ".metadata.json")).read_text()) for tag in labels
    ]
    if (
        len({r["samples_sha256"] for r in records}) != len(labels)
        or len({r["sha256"] for r in records}) != 1
        or len({r["when"] for r in records}) != len(labels)
        or (worker is not None and records[0]["sha256"] != worker)
    ):
        raise ValueError("need distinct launches of the same worker")


def holdout(
    cases: Roster, labels: tuple[str, ...], suffix: str = ".tsv"
) -> dict[str, Timings]:
    replicas(DATA, labels)
    return {tag: read(DATA / (tag + suffix), cases, recorded=True) for tag in labels}


@dataclass(frozen=True, slots=True)
class Comparison:
    launch: str
    layout: str
    kernel: str
    prediction: Fraction
    observed: Fraction

    @property
    def label(self) -> str:
        return f"{self.launch}/{self.layout}/{self.kernel}"

    @property
    def error(self) -> Fraction:
        a, b = self.prediction, self.observed
        return max(a, b) / min(a, b)


@dataclass(frozen=True, slots=True)
class Score:
    profile: str
    rows: list[Comparison]

    @property
    def worst(self) -> Comparison:
        return max(self.rows, key=lambda c: c.error)

    @property
    def misses(self) -> int:
        return sum(c.error > Fraction(6, 5) for c in self.rows)

    def regret(self) -> Fraction:
        groups = {}
        for c in self.rows:
            groups.setdefault((c.launch, c.layout), []).append(c)
        worst = Fraction(1)
        for group in groups.values():
            fastest = min(c.prediction for c in group)
            selected = max(c.observed for c in group if c.prediction == fastest)
            worst = max(worst, selected / min(c.observed for c in group))
        return worst

    def report(self, table: bool = False) -> None:
        if table:
            print(f"{self.profile}\tpredicted\tobserved\terror")
            for c in self.rows:
                print(f"{c.label}\t{c.prediction}\t{c.observed:.4f}\t{c.error:.4f}")
        choice = (
            f", worst choice among predicted winners {self.regret():.4f}× best measured"
            if len({row.kernel for row in self.rows}) > 1
            else ""
        )
        print(
            f"{self.profile}: {self.misses}/{len(self.rows)} above 1.2×, "
            f"worst {self.worst.error:.4f}× ({self.worst.label}){choice}"
        )


def compare(
    s: Seal, samples: Path | None = None
) -> tuple[dict[str, Timings], list[Score]]:
    roster = {c.name: (bitmap.COPIES, c.retired) for c in s.cases}
    measured = (
        {samples.name: read(samples, roster)} if samples else holdout(roster, TRIAL)
    )
    scores = []
    for name, model in s.result["profiles"].items():
        scores.append(
            Score(
                name,
                [
                    Comparison(
                        launch,
                        layout,
                        k,
                        Fraction(stats["loop"]["ticks"], bitmap.COPIES),
                        points[f"{layout}_{k}"],
                    )
                    for launch, points in measured.items()
                    for layout in bitmap.LAYOUTS
                    for k, stats in model["forecasts"].items()
                ],
            )
        )
    return measured, scores


def validate(s: Seal, samples: Path | None, *, table: bool) -> bool:
    measured, scores = compare(s, samples)
    for score in scores:
        score.report(table)
    if table:
        print("Diagnostics (cycles per group, unscored)")
        for name, points in measured.items():
            for k, v in points.items():
                if k.startswith(("caller_", "one_", "coupled_")):
                    print(f"{name}/{k}\t{v:.4f}")
    return all(not score.misses for score in scores)


def replay(s: Seal) -> None:
    s.replay()
    _, scores = compare(s)
    if {r.profile: r.misses for r in scores} != {
        "openPipe": 38,
        "pairs": 32,
        "ports": 32,
    }:
        raise ValueError("frozen issue-v1 misses did not reproduce")
    for score in scores:
        score.report()
    pairs = calibration()["pairs"]
    for stores, faster in ((0, False), (1, True)):
        for loads in (0, 1):
            prefix = f"duo_128_xor_{loads}{stores}_"
            minimum = min(t for n, t in pairs.items() if n.startswith(prefix))
            if (minimum < Fraction(3, 2)) != faster:
                raise ValueError("paired-store counterexample did not reproduce")
