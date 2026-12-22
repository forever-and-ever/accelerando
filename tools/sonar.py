"""Probe arrival time by racing two equal pointers, not by timing a reduction."""

import json
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from pathlib import Path
from statistics import mean, median
from subprocess import run

import callers
import cycles
import turn
import wordbench as bench
from arm import PROBE_FLAGS
from clockwork import digest
from gate import BULK, ROOT, lean
from linked import Image

CALLS = 65536
TRAIL = 6
MANIFEST = turn.DATA / "sonar.json"
MASKS = tuple(map("".join, product("sp", repeat=6)))
LAUNCHES = ("ping-a", "ping-b", "ping-c")
WORKER = "2cbccef627d0a2abac5674afce10156b5a29489d0c63d0b004560e869d0564df"


@dataclass(frozen=True, slots=True)
class Probe:
    prefix: str
    select: int
    race: bool

    @property
    def name(self) -> str:
        return f"{'race' if self.race else 'read'}_{self.prefix}_{self.select}"

    @property
    def mask(self) -> str:
        return self.prefix + ("ssss" if self.race else "s")

    @property
    def marker(self) -> int:
        for start in (0, 3):
            wave = self.prefix[start : start + 3]
            if wave.count("p") <= 1:
                return start + max(0, wave.find("p"))
        # Every early position can be displaced. Use the same source
        # for all four joins and forecast its latency in each phase.
        return 0

    @property
    def wait(self) -> int:
        return 7 - (4 + self.marker // 3)

    @property
    def pick(self) -> int:
        return self.marker if self.select == 9 else self.select

    def steps(self) -> list[str]:
        text = []
        low = []
        r = 1
        for j, shape in enumerate(self.mask):
            low.append(r)
            offset = 16 * ((7 * j + 3) % 10)
            if shape == "p":
                text.append(f"ldp x{r},x{r + 1},[x0,#{offset}]")
                r += 2
            else:
                text.append(f"ldr x{r},[x0,#{offset}]")
                r += 1
        if r > 17:
            raise ValueError("probe exhausts scratch registers")
        operand = low[self.pick]
        if self.race:
            base = low[self.marker]
            text.append(f"orr x17,x{base},x{base}")
            text.extend(["orr x17,x17,x17"] * (self.wait - 1))
            text.append(f"orr x0,x17,x{operand}")
            operand = 0
        return (
            text
            + [f"eor x0,x{operand},#0x10000"]
            + ["eor x0,x0,#0x10000"] * (TRAIL - 1)
            + ["ret"]
        )

    def assembly(self) -> str:
        return "\n".join(
            [
                ".p2align 6",
                f".global {self.name}",
                f".type {self.name},%function",
                self.name + ":",
                *self.steps(),
                f".size {self.name},.-{self.name}",
                "",
            ]
        )

    def prediction(self, times: list[list[int]]) -> Fraction:
        total = 0
        for t in times:
            selected = t[self.pick] + 4
            if self.race:
                selected = max(selected, t[self.marker] + 4 + self.wait) + 1
            total += selected + TRAIL
        return Fraction(total, 3)

    def batch(self) -> callers.Batch:
        return callers.Batch(self.name, CALLS, len(self.steps()) + 3)


def probes() -> list[Probe]:
    return [Probe(z, i, i >= 6) for z in MASKS for i in range(10)]


def forecast(tmp: Path) -> dict[str, Fraction]:
    shapes = list(dict.fromkeys(p.mask for p in probes()))
    bits = [[v == "p" for v in z] for z in shapes]
    script = tmp / "Sonar.lean"
    script.write_text(
        "import Accelerando.Schedule.Rotor\nimport Lean.Data.Json\nopen Accelerando.Joint.Rotor\nset_option maxRecDepth 8192\n"
        f"def jobs : List (List Bool) := {json.dumps(bits)}\n"
        "#eval IO.println (Lean.toJson (jobs.map fun z => (List.finRange 3).map fun a => releases a z)).compress\n"
    )
    times = dict(zip(shapes, json.loads(lean(script)), strict=True))
    return {p.name: p.prediction(times[p.mask]) for p in probes()}


def manifest(tmp: Path) -> tuple[Path, dict[str, object]]:
    items = probes()
    source = tmp / "delays.S"
    source.write_text(".text\n" + "".join(p.assembly() for p in items))
    (tmp / "functions.inc").write_text("".join(f"caller {p.name},0\n" for p in items))
    (tmp / "cases.h").write_text("".join(f"PING({p.name},{CALLS})\n" for p in items))
    path = tmp / "sonar-worker"
    caller = bench.LAB / "caller.S"
    driver = turn.LAB / "sonar.c"
    run(
        [
            *BULK,
            "clang",
            *PROBE_FLAGS,
            "-I",
            tmp,
            "-I",
            bench.MONITOR,
            driver,
            source,
            caller,
            "-o",
            path,
        ],
        check=True,
    )
    image = Image.read(path, machine=183)
    bodies = [callers.Body(p.name, image.function(p.name)) for p in items]
    for p, b in zip(items, bodies, strict=True):
        if (
            b.retired + 3 != p.batch().instructions
            or (image.vma + image.symbols[p.name]) % 64
        ):
            raise ValueError(f"{p.name}: changed probe layout")
    links = callers.direct(
        path, bodies, (("ring", "call_0_" + p.name, p.name) for p in items)
    )
    inputs = [caller, driver, bench.MONITOR / "counters.h", bench.MONITOR / "trials.h"]
    charges = forecast(tmp)
    return path, {
        "calls": CALLS,
        "inputs": {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in inputs},
        "body_digest": digest(b"".join(b.code for b in bodies)),
        "callers": links,
        "thirds": {k: int(3 * x) for k, x in charges.items()},
    }


def worker(tmp: Path) -> Path:
    path, meta = manifest(tmp)
    if meta != json.loads(MANIFEST.read_text()):
        raise ValueError("Sonar probes or predictions changed")
    return path


@dataclass(frozen=True, slots=True)
class Race:
    launch: str
    prefix: str
    delays: tuple[Fraction, ...]

    @property
    def selects(self) -> bool:
        i = self.prefix.index("p")
        return all(y < self.delays[i] for j, y in enumerate(self.delays) if i != j)


@dataclass(frozen=True, slots=True)
class Signal:
    pulses: list[cycles.Comparison]
    races: list[Race]

    def lanes(self, n: int) -> list[Race]:
        return [r for r in self.races if r.prefix[:3].count("p") == n]

    def report(self, *, table: bool) -> None:
        if table:
            print("launch\taccesses\tlane0\tlane1\tlane2")
            for r in self.races:
                print(r.launch, r.prefix, *(f"{y:.5f}" for y in r.delays), sep="\t")
        errors = [abs(x.prediction - x.observed) for x in self.pulses]
        print(
            f"First six replies: {sum(d <= Fraction(1, 100) for d in errors)}/{len(errors)} within 0.01 cycles, worst absolute error {max(errors):.4f}"
        )
        solo = self.lanes(1)
        extra = [r.delays[r.prefix.index("p")] for r in solo]
        print(
            f"Third wave: {sum(r.selects for r in solo)}/{len(solo)} displaced lanes identified; median excess {median(extra):.4f} cycles"
        )
        for n in range(4):
            maxima = [max(r.delays) for r in self.lanes(n)]
            print(
                f"{n} opening pairs: mean of largest lane excesses {mean(maxima):.4f} cycles"
            )


def compare(samples: Path | None = None) -> Signal:
    charges = json.loads(MANIFEST.read_text())["thirds"]
    tests = probes()
    if not samples:
        cycles.replicas(turn.DATA, LAUNCHES, WORKER)
    cases = [samples] if samples else [turn.DATA / f"{n}.tsv.gz" for n in LAUNCHES]
    pulses = []
    races = []
    for path in cases:
        label = path.name.split(".")[0]
        observed = callers.read(
            [p.batch() for p in tests], path, recorded=samples is None
        )
        for p in tests:
            if not p.race:
                pulses.append(
                    cycles.Comparison(
                        label,
                        p.prefix,
                        p.name,
                        Fraction(charges[p.name], 3),
                        observed[p.name].cycles,
                    )
                )
        for z in MASKS:
            base = observed[Probe(z, 9, True).name].cycles
            deltas = tuple(
                observed[Probe(z, i, True).name].cycles - base for i in range(6, 9)
            )
            races.append(Race(label, z, deltas))
    return Signal(pulses, races)


def replay(tmp: Path) -> Signal:
    worker(tmp)
    signal = compare()
    peaks = signal.lanes(1)
    if (
        len(signal.pulses) != 1152
        or any(abs(x.prediction - x.observed) > Fraction(1, 100) for x in signal.pulses)
        or len(peaks) != 72
        or [(r.launch, r.prefix) for r in peaks if not r.selects]
        != [("ping-a", "spsspp")]
    ):
        raise ValueError("Sonar validation outcome changed")
    return signal
