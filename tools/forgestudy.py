"""Pool equal-call windows within each host, never across launches."""

from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from statistics import median

import crucible
import cycles
import forge
import pendulum
from gate import check_axioms, lean
from paired import Time
from series import contents
from widen import PAIRS, Pair

HOSTS = ("hammer-a", "hammer-b", "hammer-c")
HEADER = "tour\tvariant\tcalls\tstart\tns\tcycles\tinstructions\tenabled\trunning"
TIMING = Fraction(6, 5)
RATIO = Fraction(26, 25)
DEPLOY = Fraction(21, 20)


def error(x: Fraction, y: Fraction) -> Fraction:
    return max(x / y, y / x)


@dataclass(frozen=True, slots=True)
class Forecast:
    symbol: str
    predicted: Fraction
    actual: Time
    count_error: Fraction

    def factor(self) -> Fraction:
        return error(self.actual.cycles, self.predicted)

    def reconciles(self) -> bool:
        return self.count_error <= Fraction(1, 50)


@dataclass(frozen=True, slots=True)
class Test:
    k: crucible.Strip
    paired: Forecast
    split: Forecast

    def ratio(self) -> Fraction:
        return self.split.actual.cycles / self.paired.actual.cycles

    def errors(self) -> tuple[Fraction, Fraction, Fraction]:
        q = forge.sectors(self.k.g)
        ins = Fraction(retired(self.k, True), retired(self.k, False))
        p, s = self.paired, self.split
        if q * 9 != p.predicted * 16 or q * 10 != s.predicted * 16:
            raise ValueError("bad time forecast")
        value = self.ratio()
        return (
            error(value, s.predicted / p.predicted),
            error(value, Fraction(1)),
            error(value, ins),
        )


def retired(k: crucible.Strip, split: bool) -> int:
    reps = forge.sectors(k.g) // (8 * k.g)
    return 10 + ((17 if split else 13) * k.g + 3) * reps


@dataclass(frozen=True, slots=True)
class Host:
    name: str
    times: dict[str, Time]
    tests: list[Test]
    clock: pendulum.Clock

    @property
    def rows(self) -> list[Forecast]:
        return [x for t in self.tests for x in (t.paired, t.split)]

    def errors(self) -> list[int]:
        return [
            sum(x > RATIO for x in xs)
            for xs in zip(*(t.errors() for t in self.tests), strict=True)
        ]

    def gain(self, p: Pair) -> Time:
        controls = [f"clang_{p.tag}", f"fixed_{p.tag}"]
        if p == forge.LATIN:
            controls += ["neon", "scalable"]
        return self.times[f"strip_p8_{p.tag}"].gain(self.times[k] for k in controls)

    def wins(self) -> int:
        return sum(min(a.cycles, a.ns) >= DEPLOY for a in map(self.gain, PAIRS))

    def paced(self) -> list[str]:
        a = self.times["strip_p8_u8_16"]
        return [
            p
            for p in forge.PACES
            if self.times[p].cycles < a.cycles and self.times[p].ns < a.ns
        ]

    def misses(self) -> int:
        return sum(x.factor() > TIMING for x in self.rows)

    def slowest_selected(self) -> Fraction:
        return max(self.times[f"strip_p8_{p.tag}"].cycles for p in PAIRS)

    def passed(self) -> bool:
        return (
            not self.misses()
            and self.errors()[0] == 0
            and all(x.reconciles() for x in self.rows)
            and self.wins() == len(PAIRS)
            and self.clock.locked()
            and self.clock.store.fits(10 / 9, 1.04)
            and self.clock.scalar.fits(1, 1.005)
        )

    def report(self, *, table: bool = False) -> None:
        if table:
            print("function\tprediction\tcycles\tns\terror\tinstruction_residual")
            for x in self.rows:
                print(
                    f"{x.symbol}\t{x.predicted}\t{x.actual.cycles:.2f}\t{x.actual.ns:.2f}\t{x.factor():.4f}\t{x.count_error:.6f}"
                )
        w = max(self.rows, key=lambda x: x.factor())
        c = sum(not x.reconciles() for x in self.rows)
        ratio, parity, counts = self.errors()
        print(
            f"{self.name} · >1.20×: {self.misses()}/{len(self.rows)} · worst {w.symbol} {w.factor():.4f}× · PMU misses {c}"
        )
        print(
            f"  STR/STP median {median(t.ratio() for t in self.tests):.4f}× · >1.04×: 10/9 {ratio}, parity {parity}, instructions {counts} / {len(self.tests)}"
        )
        print(
            f"  vs compiler {self.wins()}/12 ≥1.05× · pacing wins {len(self.paced())}/8"
        )
        print("  " + self.clock.label())


def read(tag: str, path: Path, *, recorded: bool) -> Host:
    data = contents(path)
    header, *lines = data.decode("ascii").splitlines()
    if recorded:
        cycles.identity(path, data, len(lines))
    groups = forge.doublets()
    order = {a.name: (i, 0) for i, (a, _) in enumerate(groups)}
    order.update({b.name: (i, 1) for i, (_, b) in enumerate(groups)})
    gross = forge.TOURS * 4 * len(groups)
    if (
        header != HEADER
        or len(order) != 2 * len(groups)
        or len(lines) != gross + 2 + 4 * forge.QUARTER
    ):
        raise ValueError(f"{tag}: incomplete worker output")
    samples: dict[str, list[tuple[int, int, int]]] = {k: [] for k in order}
    end = 0
    previous = -1
    for j, row in enumerate(lines[:gross]):
        tour, name, *fields = row.split("\t")
        if name not in order or not all(s.isdecimal() for s in [tour, *fields]):
            raise ValueError(f"{tag}: unknown arm or invalid field at {j}")
        p, arm = order[name]
        rep, slot = divmod(j, 4 * len(groups))
        it = slot % 4
        calls, start, ns, ticks, ins, enabled, running = map(int, fields)
        if (
            rep != int(tour)
            or arm != (((p + rep) & 1) ^ int(it in (1, 2)))
            or (it and p != previous)
            or len(samples[name]) // 2 != rep
            or start < end
            or calls != forge.CALLS
            or min(ns, ticks, ins, running) <= 0
            or enabled != running
        ):
            raise ValueError(f"{tag}: order, timestamp or PMU mismatch at {j}")
        samples[name].append((ticks, ns, ins))
        previous = p
        end = start + ns
    count = forge.TOURS * 2
    if any(len(xs) != count for xs in samples.values()):
        raise ValueError(f"{tag}: missing tours")
    times = {
        k: Time(
            Fraction(sum(a for a, _, _ in xs), forge.CALLS * count),
            Fraction(sum(b for _, b, _ in xs), forge.CALLS * count),
        )
        for k, xs in samples.items()
    }

    def measure(k: crucible.Strip, *, split: bool) -> Forecast:
        name = k.symbol("s" if split else "p")
        price = Fraction(forge.sectors(k.g) * (10 if split else 9), 16)
        expected = retired(k, split) + 5
        residual = max(
            abs(Fraction(n, forge.CALLS) - expected) for _, _, n in samples[name]
        )
        return Forecast(name, price, times[name], residual)

    tests = [
        Test(k, measure(k, split=False), measure(k, split=True))
        for k in crucible.STRIPS
    ]
    return Host(tag, times, tests, pendulum.score(lines[gross:]))


def compare(seal: crucible.Seal, path: Path | None = None) -> list[Host]:
    worker = forge.audit(seal)
    if path is not None:
        return [read("external", path, recorded=False)]
    cycles.replicas(forge.DATA, HOSTS, worker)
    return [read(k, forge.DATA / (k + ".tsv.gz"), recorded=True) for k in HOSTS]


def margin(tmp: Path, hosts: list[Host]) -> None:
    """Instantiate the conditional bandwidth bound with every selected sample."""
    proof = [
        "import Accelerando.Results.Crucible.Hammer",
        "namespace Accelerando.Crucible.Hammer",
    ]
    names = []
    for index, host in enumerate(hosts):
        for p in PAIRS:
            ticks = host.times[f"strip_p8_{p.tag}"].cycles * (
                forge.CALLS * forge.TOURS * 2
            )
            if ticks.denominator != 1:
                raise ValueError("nonintegral measured cycle count")
            name = f"sample_{index}_{p.tag}"
            proof += [
                f"theorem {name} (runs : List Trial) (fields : Protocol runs) (d : Nat)",
                "    (rate : Streak.Envelope Stroke.work runs d 52 25 (6*256)) :",
                f"    10*{ticks.numerator} ≤ 11*d := tenth fields (by decide +kernel) rate",
                f"#print axioms {name}",
            ]
            names.append(f"Crucible.Hammer.{name}")
    source = tmp / "Hammer.lean"
    source.write_text("\n".join(proof) + "\nend Accelerando.Crucible.Hammer\n")
    check_axioms(lean(source).splitlines(), tuple(names))


def replay(tmp: Path, seal: crucible.Seal) -> list[Host]:
    hosts = compare(seal)
    for h, counts in zip(
        hosts,
        [(22, 91, 96, 501, 6), (19, 94, 96, 398, 13), (24, 89, 96, 408, 0)],
        strict=True,
    ):
        if (
            h.misses()
            or any(not x.reconciles() for x in h.rows)
            or (*h.errors(), h.clock.releases, h.clock.aligned) != counts
            or not h.clock.locked()
            or h.clock.peak_ns != 340002
            or not h.clock.store.fits(10 / 9, 1.04)
            or not h.clock.scalar.fits(1, 1.005)
            or h.wins() != len(PAIRS)
            or h.paced()
            or h.slowest_selected() > 268
        ):
            raise ValueError(f"{h.name}: changed widening time or phase evidence")
    margin(tmp, hosts)
    return hosts
