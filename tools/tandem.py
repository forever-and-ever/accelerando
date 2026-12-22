"""Run the same linked XOR through fixed, rotating and data-dependent callers."""

import json
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from subprocess import run

import callers
import cycles
import dense
import salvo
from arm import PROBE_FLAGS
from callers import Batch, Body, Timing
from clockwork import digest
from gate import BULK, ROOT
from maskbench import MONITOR

LAB = ROOT / "calibration/tandem"
COMPILER = LAB / "clang23.tsv"
COHORT = salvo.DATA / "cohort.json"
WITNESS = "mixed"
VECS = dense.symbol("xor", 512)
METHODS = {WITNESS: salvo.NAME, "plain": "plain", "unrolled": "unrolled", "dense": VECS}
WORKER = "e5b0c4572c12731b37ac342ecaf4397b4482ce8363c15564d42c697a06a27d40"
LAUNCHES = ("pace-a", "pace-b", "pace-c")


def controls() -> list[Body]:
    return [
        Body(name, bytes.fromhex(code))
        for name, code in (
            line.split("\t") for line in COMPILER.read_text().splitlines()
        )
    ]


@dataclass(frozen=True, slots=True)
class Case:
    phase: tuple[int, int, int]
    method: str
    mode: int = 0
    span: int = 1

    @property
    def layout(self) -> str:
        d, a, b = self.phase
        return f"{(a - d) // 16}{(b - d) // 16}r{d // 16}"

    @property
    def name(self) -> str:
        return f"{self.layout}_{self.mode}_{self.span}_{self.method}"

    @property
    def symbol(self) -> str:
        return METHODS[self.method]

    @property
    def loop(self) -> str:
        return f"call_{self.mode}_{self.symbol}"

    @property
    def overhead(self) -> int:
        return 9 if self.mode else 6

    def cell(self) -> str:
        d, a, b = self.phase
        return f"CELL({self.name},{self.loop},{d},{a},{b},65536,{self.span})\n"


def suite() -> list[Case]:
    return [
        Case((d, d + a, d + b), method, mode, span)
        for a, b in ((0, 64), (64, 0))
        for d in range(0, 128, 16)
        for method in METHODS
        for mode, span in (
            [(0, 1)] + ([(1, 2**k) for k in range(6)] + [(2, 2)] if d <= 16 else [])
        )
    ]


def build(tmp: Path, exe: Path) -> None:
    forms = dict.fromkeys(f"caller {c.symbol},{c.mode}\n" for c in suite())
    (tmp / "functions.inc").write_text("".join(forms))
    (tmp / "cases.h").write_text("".join(c.cell() for c in suite()))
    frozen = tmp / "controls.S"
    frozen.write_text(".text\n" + "".join(b.assembly() for b in controls()))
    run(
        [
            *BULK,
            "clang",
            *PROBE_FLAGS,
            "-I",
            tmp,
            "-I",
            MONITOR,
            "-DWIDTH=512",
            "-DACCELERANDO_MASK_BYTES=512",
            LAB / "driver.c",
            LAB / "caller.S",
            frozen,
            salvo.SOURCE,
            dense.SOURCE / "mask.S",
            "-o",
            exe,
        ],
        check=True,
    )


def roster(seal: salvo.Seal, panel: dense.Seal) -> dict[str, Body]:
    result = {body.name: body for body in controls()}
    for name, s in ((salvo.NAME, seal), (VECS, panel)):
        result[name] = Body(name, bytes.fromhex(s.result["symbols"][name]["hex"]))
    return result


def identity(exe: Path, bodies: dict[str, Body]) -> dict[str, object]:
    cases = ((str(c.mode), c.loop, c.symbol) for c in suite())
    src = [
        LAB / "control.c",
        COMPILER,
        LAB / "caller.S",
        LAB / "driver.c",
        MONITOR / "counters.h",
    ]
    return {
        "callers": callers.direct(exe, bodies.values(), cases),
        "compiler": "Clang 23.1.7 (-O3 -mcpu=neoverse-v3)",
        "inputs": {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in src},
        "functions": {n: b.summary() for n, b in bodies.items()},
        "cases": digest("".join(c.cell() for c in suite()).encode()),
    }


def worker(tmp: Path, bodies: dict[str, Body]) -> Path:
    exe = tmp / "worker-pace"
    build(tmp, exe)
    if identity(exe, bodies) != json.loads(COHORT.read_text()):
        raise ValueError("xor4096 worker differs from the frozen cohort")
    return exe


def batches(bodies: dict[str, Body]) -> list[Batch]:
    return [
        Batch(c.name, 65536, bodies[c.symbol].retired + c.overhead) for c in suite()
    ]


@dataclass(frozen=True, slots=True)
class Study:
    floor: Fraction
    launches: dict[str, dict[str, Timing]]

    def hot(self):
        for name, values in self.launches.items():
            for c in suite():
                if c.method == WITNESS and not c.mode:
                    yield (
                        name,
                        c.layout,
                        {m: values[Case(c.phase, m).name] for m in METHODS},
                    )

    def forecast(self) -> cycles.Score:
        return cycles.Score(
            "banks-v1/gross",
            [
                cycles.Comparison(n, l, WITNESS, self.floor, x[WITNESS].cycles)
                for n, l, x in self.hot()
            ],
        )

    def scale(self, dependent: bool) -> list[Fraction]:
        return [
            data[c.name].cycles
            / data[Case(c.phase, c.method, 1, 2 if dependent else 1).name].cycles
            for data in self.launches.values()
            for c in suite()
            if c.mode == (2 if dependent else 1) and c.span == 2
        ]

    def report(self, *, table: bool) -> None:
        if table:
            print("launch\tlayout\tmethod\tcaller\tblocks\tcycles\tns")
            for launch, data in self.launches.items():
                for c in suite():
                    t = data[c.name]
                    mode = ("fixed", "rotate", "chain")[c.mode]
                    print(
                        f"{launch}\t{c.layout}\t{c.method}\t{mode}\t{c.span}\t{t.cycles:.3f}\t{t.ns:.3f}"
                    )
        for name in self.launches:
            cells = [x for n, _, x in self.hot() if n == name]
            samples = [x[WITNESS].cycles for x in cells]
            wins = sum(
                all(x[m].cycles > x[WITNESS].cycles for m in METHODS if m != WITNESS)
                for x in cells
            )
            print(
                f"{name}: {min(samples):.3f}–{max(samples):.3f} gross cycles, {wins}/{len(samples)} beat all controls"
            )
        scale, chain = self.scale(False), self.scale(True)
        print(
            f"≥5% cost for 2 vs 1 rotating blocks: {sum(r >= Fraction(21, 20) for r in scale)}/{len(scale)}"
        )
        print(
            f"Dependent slower than rotating: {sum(r > 1 for r in chain)}/{len(chain)}"
        )
        self.forecast().report()


def compare(
    seal: salvo.Seal, bodies: dict[str, Body], samples: Path | None = None
) -> Study:
    trials = batches(bodies)
    if samples:
        return Study(seal.minimum, {samples.name: callers.read(trials, samples)})
    cycles.replicas(salvo.DATA, LAUNCHES, WORKER)
    return Study(
        seal.minimum,
        {
            n: callers.read(trials, salvo.DATA / f"{n}.tsv.gz", recorded=True)
            for n in LAUNCHES
        },
    )


def replay(seal: salvo.Seal, bodies: dict[str, Body]) -> Study:
    study = compare(seal, bodies)
    if (
        study.forecast().misses != 48
        or any(row.observed < row.prediction for row in study.forecast().rows)
        or any(
            all(x[m].cycles > x[WITNESS].cycles for m in METHODS if m != WITNESS)
            for _, _, x in study.hot()
        )
        or max(study.scale(False)) >= Fraction(21, 20)
        or sum(r > 1 for r in study.scale(True)) != 47
    ):
        raise ValueError("xor4096 comparison did not reproduce")
    return study
