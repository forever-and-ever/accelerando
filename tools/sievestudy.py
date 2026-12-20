"""Score each whole launch. A failed adoption test cannot be averaged away."""

import json
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from statistics import median, median_low

import cycles
import sieve
import sievebench as bench
from callers import HEADER
from clockwork import digest
from series import ROUNDS, contents
from sievebench import ARMS, DATA, PANELS, Case

COHORTS = {f"{p}-{c}": (p, c) for p in PANELS for c in bench.CPUS}
PRIMARY = {"scan": 110, "read": 110, "merge": 102, "decode": 100}
SHUFFLED = {"read": 105, "merge": 105}


@dataclass(frozen=True, slots=True)
class Time:
    cycles: Fraction
    ns: Fraction


@dataclass(frozen=True, slots=True)
class Row:
    launch: str
    case: Case
    times: tuple[Time, ...]

    def gain(self) -> Time:
        controls = self.times[1:-1] if self.case.task == "scan" else self.times[:-1]
        return Time(
            min(t.cycles for t in controls) / self.times[-1].cycles,
            min(t.ns for t in controls) / self.times[-1].ns,
        )


def read(panel: str, tag: str, path: Path, *, recorded: bool) -> list[Row]:
    data = contents(path)
    header, *rows = data.decode("ascii").splitlines()
    if recorded:
        cycles.identity(path, data, len(rows))
    cases = bench.cases(panel)
    labels = {
        f"{c.name}_{i}": (c, arm) for c in cases for i, arm in enumerate(ARMS[c.task])
    }
    if header != HEADER.replace("burst", "reused_mod64") or len(rows) != ROUNDS * len(
        labels
    ):
        raise ValueError(f"{path}: wrong header or cohort size")
    samples: dict[str, list[tuple[int, int]]] = {k: [] for k in labels}
    stop = 0
    base = rows[0].split("\t")[2]
    for index, line in enumerate(rows):
        fields = line.split("\t")
        if (
            len(fields) != 10
            or fields[1] not in labels
            or not all(x.isdecimal() for x in fields[2:])
        ):
            raise ValueError(f"{path}: malformed row {index}")
        trial, key = fields[:2]
        c, arm = labels[key]
        turn = index // len(labels)
        offset, calls, start, ns, ticks, insns, enabled, running = map(int, fields[2:])
        if (
            trial != str(turn)
            or len(samples[key]) != turn
            or calls != c.calls
            or offset >= 64
            or fields[2] != base
            or start < stop
            or min(ns, ticks, running, insns) <= 0
            or enabled != running
        ):
            raise ValueError(f"{path}: invalid counters or order at {trial}/{key}")
        # Both linked workers retire 16 caller and 7 adapter instructions
        # per bare call. Slack is per burst for meter and loop boundaries.
        if arm == "bare" and abs(insns - (c.retired + 23) * calls) > 500:
            raise ValueError(f"{path}: unexpected path length at {trial}/{key}")
        stop = start + ns
        samples[key].append((ticks, ns))

    def measure(c: Case, i: int) -> Time:
        ticks, ns = zip(*samples[f"{c.name}_{i}"], strict=True)
        return Time(
            Fraction(median_low(ticks), c.calls), Fraction(median_low(ns), c.calls)
        )

    return [
        Row(tag, c, tuple(measure(c, i) for i in range(len(ARMS[c.task]))))
        for c in cases
    ]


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


@dataclass(frozen=True, slots=True)
class Study:
    rows: list[Row]

    def gates(self) -> list[Gate]:
        out = []
        for size, limits in ((4096, PRIMARY), (0, SHUFFLED)):
            groups: dict[tuple[str, str], list[Time]] = {}
            for row in self.rows:
                c = row.case
                if c.size == size and c.kind == "a" and c.task in limits:
                    groups.setdefault((row.launch, c.task), []).append(row.gain())
            for (launch, task), xs in groups.items():
                ratio = Time(median(x.cycles for x in xs), median(x.ns for x in xs))
                won = sum(min(x.cycles, x.ns) > 1 for x in xs)
                out.append(Gate(launch, task, size, ratio, len(xs), won, limits[task]))
        return out

    def score(self) -> cycles.Score:
        return cycles.Score(
            "sieve-v1",
            [
                cycles.Comparison(
                    r.launch,
                    r.case.name,
                    "bare",
                    Fraction(r.case.sectors, 3),
                    r.times[0].cycles,
                )
                for r in self.rows
                if r.case.task == "scan" and r.case.size <= 16384 and r.case.kind == "a"
            ],
        )

    def passes(self) -> bool:
        return not self.score().misses and all(g.passed() for g in self.gates())

    def report(self, *, table: bool) -> None:
        if table:
            print("launch\tcase\tarm\tcycles\tns")
            for r in self.rows:
                for arm, t in zip(ARMS[r.case.task], r.times, strict=True):
                    print(
                        f"{r.launch}\t{r.case.name}\t{arm}\t{t.cycles:.4f}\t{t.ns:.4f}"
                    )
        print("Adoption · median ratio vs best alternative at each offset")
        print("launch      task    bytes   cycles       ns   wins     gate")
        for g in self.gates():
            label = str(g.size) if g.size else "mix"
            print(
                f"{g.launch:11} {g.task:7} {label:>5}  {g.ratio.cycles:7.4f}  {g.ratio.ns:7.4f} "
                f"{g.wins:3}/{g.count:<2}  {g.minimum / 100:5.2f}  {'pass' if g.passed() else 'fail'}"
            )
        score = self.score()
        if score.rows:
            score.report()


def compare(
    seal: sieve.Seal, cohort: str | None = None, samples: Path | None = None
) -> Study:
    frozen = json.loads((DATA / "freeze.json").read_text())
    if frozen["inputs"] != bench.inputs():
        raise ValueError("Sieve worker inputs changed")
    rows = []
    for name, (panel, cpu) in COHORTS.items():
        if cohort and name != cohort:
            continue
        entry = frozen[panel][cpu]
        if entry["symbols"][bench.SYMBOL] != digest(seal.code) or entry != bench.freeze(
            panel, entry["symbols"], entry["worker"]
        ):
            raise ValueError(f"{name}: changed kernel or case selection")
        if samples is not None:
            rows.extend(read(panel, name, samples, recorded=False))
        else:
            labels = tuple(f"{panel}{bench.CPUS.index(cpu)}-{x}" for x in "abc")
            cycles.replicas(DATA, labels, entry["worker"])
            for tag in labels:
                rows.extend(read(panel, tag, DATA / (tag + ".tsv.gz"), recorded=True))
    if not rows:
        raise ValueError("no matching Sieve cohorts")
    return Study(rows)


def replay(seal: sieve.Seal) -> Study:
    study = compare(seal)
    score = study.score()
    passed = {(g.task, g.size): 0 for g in study.gates()}
    for g in study.gates():
        passed[g.task, g.size] += int(g.passed())
    if (
        len(score.rows) != 480
        or score.misses != 480
        or passed
        != {
            ("scan", 4096): 6,
            ("read", 4096): 6,
            ("merge", 4096): 6,
            ("decode", 4096): 6,
            ("read", 0): 6,
            ("merge", 0): 2,
        }
    ):
        raise ValueError("Sieve prediction or adoption outcome changed")
    return study
