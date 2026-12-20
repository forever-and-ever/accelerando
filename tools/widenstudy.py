"""Replay full Graviton5 launches and distinguish three different questions."""

import json
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

import cycles
import widen
import widenbench as bench
from clockwork import digest
from paired import Gate, Time
from rustbench import CPUS
from series import ROUNDS, contents
from widenbench import BUFFER, DATA, FRESH, PANELS, Case, variants

COHORTS = {f"{p}-{c}": (p, c) for p in PANELS for c in CPUS}
HEADER = "round\tvariant\tcalls\tstart\tns\tcycles\tinstructions\tenabled\trunning"


@dataclass(frozen=True, slots=True)
class Row:
    launch: str
    panel: str
    case: Case
    times: dict[str, Time]

    def gain(self, *, fresh: bool = False) -> Time:
        _, _, rust, clang, wide = variants(self.case.pair)
        if fresh:
            return self.times["append_vec"].gain(self.times[k] for k in FRESH[:-1])
        return self.times[wide].gain(
            self.times[k] for k in (rust, clang, *BUFFER) if k in self.times
        )

    def split(self) -> Fraction:
        base, twin = variants(self.case.pair)[:2]
        return self.times[twin].cycles / self.times[base].cycles

    def timed(self) -> bool:
        return self.panel == "twist" and 4096 <= self.case.size <= 16384


def read(panel: str, tag: str, path: Path, *, recorded: bool) -> list[Row]:
    data = contents(path)
    header, *rows = data.decode("ascii").splitlines()
    if recorded:
        cycles.identity(path, data, len(rows))
    cases = bench.cases(panel)
    labels = {
        f"{c.name}_{i}": (c, f) for c in cases for i, f in enumerate(c.arms(panel))
    }
    if header != HEADER or len(rows) != ROUNDS * len(labels):
        raise ValueError(f"{path}: wrong header or cohort size")
    samples: dict[str, list[tuple[int, int]]] = {k: [] for k in labels}
    stop = 0
    for index, line in enumerate(rows):
        fields = line.split("\t")
        if (
            len(fields) != 9
            or fields[1] not in labels
            or not all(x.isdecimal() for x in fields[2:])
        ):
            raise ValueError(f"{path}: malformed row {index}")
        trial, key = fields[:2]
        c, arm = labels[key]
        turn = index // len(labels)
        calls, start, ns, ticks, insns, enabled, running = map(int, fields[2:])
        if (
            trial != str(turn)
            or len(samples[key]) != turn
            or calls != c.calls
            or start < stop
            or min(ns, ticks, running, insns) <= 0
            or enabled != running
        ):
            raise ValueError(f"{path}: counters or order at {trial}/{key}")
        base, twin = variants(c.pair)[:2]
        if c.layout == "fixed" and arm in (base, twin):
            predicted = c.retired(split=arm == twin) * calls + 11 * calls // 2
            if abs(insns - predicted) > 500:
                raise ValueError(f"{path}: unexpected path at {trial}/{key}")
        samples[key].append((ticks, ns))
        stop = start + ns
    return [
        Row(
            tag,
            panel,
            c,
            {
                f: Time.per_call(samples[f"{c.name}_{i}"], c.calls)
                for i, f in enumerate(c.arms(panel))
            },
        )
        for c in cases
    ]


@dataclass(frozen=True, slots=True)
class Study:
    rows: list[Row]

    def gates(self) -> list[Gate]:
        groups: dict[tuple[str, str], list[Time]] = {}
        for r in self.rows:
            c = r.case
            if c.layout != "fixed" or c.size != 8192:
                continue
            task = c.pair.tag if r.panel == "twist" else "buffer"
            groups.setdefault((r.launch, task), []).append(r.gain())
            if r.panel == "folio":
                groups.setdefault((r.launch, "vector"), []).append(r.gain(fresh=True))
        return [
            Gate.score(tag, task, 8192, gains, 105)
            for (tag, task), gains in groups.items()
        ]

    def score(self) -> cycles.Score:
        return cycles.Score(
            "cast-v1",
            [
                cycles.Comparison(
                    r.launch,
                    r.case.name,
                    f,
                    Fraction(r.case.sectors, 2),
                    r.times[f].cycles,
                )
                for r in self.rows
                if r.timed()
                for f in variants(r.case.pair)[:2]
            ],
        )

    def spreads(self) -> list[Fraction]:
        return [max(r.split(), 1 / r.split()) for r in self.rows if r.timed()]

    def passes(self) -> bool:
        return (
            all(g.passed() for g in self.gates())
            and not self.score().misses
            and all(x <= Fraction(21, 20) for x in self.spreads())
        )

    def report(self, *, table: bool) -> None:
        if table:
            print("launch\tcase\tarm\tcycles\tns")
            for row in self.rows:
                for arm, t in row.times.items():
                    print(
                        f"{row.launch}\t{row.case.name}\t{arm}\t{t.cycles:.4f}\t{t.ns:.4f}"
                    )
        print("8192 B output · median throughput vs fastest control · minimum 1.05×")
        print("launch        task       cycles        ns    wins   gate")
        for g in self.gates():
            print(
                f"{g.launch:13} {g.task:8} {g.ratio.cycles:8.4f}  {g.ratio.ns:8.4f}  "
                f"{g.wins:3}/{g.count:<2}   {'pass' if g.passed() else 'fail'}"
            )
        score = self.score()
        if score.rows:
            score.report()
            gaps = self.spreads()
            print(
                f"Equal-price twins: {sum(x > Fraction(21, 20) for x in gaps)}/{len(gaps)} "
                f"over 1.05× · worst {max(gaps):.4f}×"
            )


def compare(
    seal: widen.Seal, cohort: str | None = None, samples: Path | None = None
) -> Study:
    frozen = json.loads((DATA / "freeze.json").read_text())
    if frozen["inputs"] != bench.inputs():
        raise ValueError("widening worker inputs changed")
    rows = []
    for name, (panel, cpu) in COHORTS.items():
        if cohort and name != cohort:
            continue
        entry = frozen[panel][cpu]
        tags = bench.PAIRS if panel == "twist" else (bench.LATIN,)
        if any(
            entry["symbols"][f] != digest(seal.bodies[f])
            for p in tags
            for f in variants(p)[:2]
        ):
            raise ValueError(f"{name}: a measured kernel changed")
        if entry != bench.freeze(panel, entry["symbols"], entry["worker"]):
            raise ValueError(f"{name}: changed matrix")
        if samples is not None:
            rows.extend(read(panel, name, samples, recorded=False))
        else:
            labels = tuple(f"{panel}{CPUS.index(cpu)}-{letter}" for letter in "abc")
            cycles.replicas(DATA, labels, entry["worker"])
            for tag in labels:
                rows.extend(read(panel, tag, DATA / (tag + ".tsv.gz"), recorded=True))
    if not rows:
        raise ValueError("empty conversion study")
    return Study(rows)


def replay(seal: widen.Seal) -> Study:
    study = compare(seal)
    score = study.score()
    trials = {k: [] for k in ("buffer", "vector", "pair")}
    for g in study.gates():
        trials[g.task if g.task in ("buffer", "vector") else "pair"].append(g)
    witness = [
        r
        for r in study.rows
        if r.launch == "twist0-a" and r.case.name == "u32_64_1024_60_56_fi"
    ]
    if len(witness) != 1 or tuple(
        witness[0].times[k].cycles * witness[0].case.calls
        for k in variants(witness[0].case.pair)[:2]
    ) != (132469, 179842):
        raise ValueError("missing projection collision for Widen.blind")
    result = {
        k: (len(xs), sum(g.passed() for g in xs), sum(g.wins for g in xs))
        for k, xs in trials.items()
    }
    if (
        result != {"buffer": (6, 6, 358), "vector": (6, 0, 208), "pair": (72, 72, 1135)}
        or len(score.rows) != 3168
        or score.misses != 1208
        or sum(x > Fraction(21, 20) for x in study.spreads()) != 1185
    ):
        raise ValueError("changed widening receipts or gates")
    return study
