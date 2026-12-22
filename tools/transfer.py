"""One instruction stream per panel, across three Graviton generations."""

import json
import re
from collections.abc import Callable, Iterator, Mapping
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from statistics import median_low
from subprocess import run

import forge
from arm import PROBE_FLAGS
from clockwork import digest, executable
from gate import BULK, EVIDENCE, ROOT
from series import ROUNDS, contents

HERE = ROOT / "calibration/transfer"
DATA = EVIDENCE / "transfer"
ARCH = "-march=armv8.2-a+sve"
ANCHOR = (
    HERE / "anchor.c",
    HERE / "anchor.S",
    forge.HERE / "relay.S",
    forge.SHARED / "trials.h",
    forge.SHARED / "counters.h",
)
HEADER = (
    "round\tvariant\tburst\tcalls\tstart\tns\tcycles\tinstructions\tenabled\trunning"
)
CALLS = 8192
UNROLLS = (2, 4, 8)


@dataclass(frozen=True, slots=True)
class Mix:
    form: str
    load: int
    pair: int
    solo: int
    g: int

    @property
    def name(self) -> str:
        return f"{self.form}{self.load}{self.pair}{self.solo}_{self.g}"

    def retired(self, vl: int) -> int:
        if self.form == "a":
            rows = 1024 // vl
            return (
                9
                + rows * (2 * self.load + 2 * self.solo + 2)
                + 2 * (rows // self.g)
                + 1
                + 5
            )
        vector = self.form == "t"
        prep = 11 if vector else 12
        reads = self.load + 8 if vector else 2 * self.load
        return (
            prep
            + 64 * (reads + self.pair + 2 * self.solo + 1)
            + (64 // self.g) * 3
            + 1
            + 5
        )

    def declare(self) -> str:
        return f"ARM({self.name},{self.load},{self.pair},{self.solo},{self.g},{'zqta'.index(self.form)})"


MIXES = tuple(
    Mix(form, load, pair, solo, g)
    for g in UNROLLS
    for form in "zqta"
    for load in range(5)
    for pair in range(5)
    for solo in range(5 - pair)
    if (form == "z" and load + pair + solo)
    or (form == "q" and load)
    or (form == "t" and load in (0, 4))
    or (form == "a" and (load, pair, solo) in ((4, 0, 0), (0, 0, 4), (4, 0, 4)))
)
ROSTER = {mix.name: mix for mix in MIXES}


def tuples() -> str:
    return "".join(mix.declare() + "\n" for mix in MIXES)


def anchor(tmp: Path, target: Path) -> dict[str, str]:
    (tmp / "tuples.h").write_text(tuples())
    run(
        [
            *BULK,
            "clang",
            *PROBE_FLAGS,
            ARCH,
            "-I",
            forge.SHARED,
            "-I",
            tmp,
            *ANCHOR[:3],
            "-o",
            target,
        ],
        check=True,
    )
    image = executable(target)
    return {name: digest(image.function(name)) for name in (*ROSTER, "relay")}


@dataclass(frozen=True, slots=True)
class Calibration:
    frequency: int
    length: int
    times: dict[str, Fraction]
    count_error: Fraction
    wall: dict[str, Fraction]
    instructions: dict[str, Fraction]


def read(
    path: Path,
    roster: Mapping[str, Callable[[int], int | None]] | None = None,
    *,
    repeat: int = CALLS,
) -> Calibration:
    if roster is None:
        roster = {mix.name: mix.retired for mix in MIXES}
    clock, header, *rows = contents(path).decode("ascii").splitlines()
    tag, hz, vl = clock.split("\t")
    if tag != "clock" or not hz.isdecimal() or int(hz) == 0 or vl not in ("16", "32"):
        raise ValueError(f"{path}: missing timer or vector length")
    if header != HEADER or len(rows) != ROUNDS * len(roster):
        raise ValueError(f"{path}: incomplete anchor matrix")
    samples: dict[str, list[int]] = {k: [] for k in roster}
    elapsed: dict[str, list[int]] = {k: [] for k in roster}
    retired: dict[str, list[int]] = {k: [] for k in roster}
    residual = 0
    for i, row in enumerate(rows):
        trial, name, *fields = row.split("\t")
        if name not in samples or not all(x.isdecimal() for x in (trial, *fields)):
            raise ValueError(f"{path}: invalid sample")
        burst, calls, _, ns, ticks, insns, enabled, running = map(int, fields)
        if (
            int(trial) != len(samples[name])
            or int(trial) != i // len(roster)
            or burst
            or calls != repeat
            or min(ticks, ns, running, insns) <= 0
            or enabled != running
        ):
            raise ValueError(f"{path}: invalid timing at {name} round {trial}")
        if (expect := roster[name](int(vl))) is not None:
            residual = max(residual, abs(insns - calls * expect))
        elapsed[name].append(ns)
        retired[name].append(insns)
        samples[name].append(ticks)
    if any(len(v) != ROUNDS for v in samples.values()):
        raise ValueError(f"{path}: not all arms ran {ROUNDS} times")
    return Calibration(
        int(hz),
        int(vl),
        {k: Fraction(median_low(v), repeat) for k, v in samples.items()},
        Fraction(residual, repeat),
        {k: Fraction(median_low(v), repeat) for k, v in elapsed.items()},
        {k: Fraction(median_low(v), repeat) for k, v in retired.items()},
    )


@dataclass(frozen=True, slots=True)
class Pulse:
    tag: str
    mask: str
    load: bool

    @property
    def name(self) -> str:
        return ("z" if self.load else "f") + self.tag

    def retired(self, _: int) -> int:
        return (
            12
            + 2 * 64
            + 256
            + self.mask.count("s")
            + (512 if self.load else 0)
            + 2
            + 1
            + 5
        )

    def body(self) -> str:
        name = self.name
        code = [
            ".p2align 6",
            f".global {name}",
            name + ":",
            "ldp q0,q1,[x0]",
            "ldp q2,q3,[x0,#32]",
            "ldp q4,q5,[x0,#64]",
            "ldp q6,q7,[x0,#96]",
            "ptrue p0.d,vl2",
            *(f"mov x{j + 2},#{2 * j}" for j in range(1, 8)),
            "1:",
        ]
        for j, c in enumerate(self.mask):
            r = 2 * (j % 4)
            off = r * 16
            if self.load:
                for i in (r, r + 1):
                    source = "x0" if i == 0 else f"x0,x{i + 2},lsl #3"
                    code.append(f"ld1d {{z{i}.d}},p0/z,[{source}]")
            if c == "p":
                code.append(f"stp q{r},q{r + 1},[x2,#{off}]")
            else:
                code.extend([f"str q{r},[x2,#{off}]", f"str q{r + 1},[x2,#{off + 16}]"])
            if j % 4 == 3:
                code.extend(["add x0,x0,#128", "add x2,x2,#128"])
        code.extend(["subs x1,x1,#1", "b.ne 1b", "ret"])
        return "\n".join(code)


def gaps() -> Iterator[tuple[str, str]]:
    for n in (*range(1, 41), 48, 56, 63, 64, 80, 96, 127, 128):
        period = 64 if n < 64 else 256
        yield f"gap{n}", ("p" * (period - n) + "s" * n) * (256 // period)
    for p in (1, 2, 4, 8, 16):
        for n in (
            2,
            4,
            6,
            8,
            10,
            12,
            16,
            20,
            24,
            28,
            32,
            36,
            40,
            44,
            48,
            60,
            76,
            96,
            120,
            128,
            160,
            192,
        ):
            yield (
                f"tick{p}_{n}",
                ("p" * p + "s" * n) * (256 // (p + n)) + "s" * (256 % (p + n)),
            )
    for d in (2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16):
        for k in (4, 8, 12, 16, 24):
            if d * k <= 64:
                a = ("p" + "s" * (4 * d - 1)) * k
                yield f"band{d}_{k}", a + "s" * (256 - len(a))
    yield "single", "s" * 256
    yield "pair", "p" * 256


PULSES = tuple(Pulse(tag, mask, load) for tag, mask in gaps() for load in (False, True))
LAPSE = {p.name: p.retired for p in PULSES}


def lapse(tmp: Path, target: Path) -> str:
    (tmp / "tuples.h").write_text(
        "\n".join(f"ARM({p.name},{4 if p.load else 0},4,0,64,0)" for p in PULSES)
    )
    path = tmp / "invest.S"
    path.write_text(".text\n" + "\n".join(p.body() for p in PULSES) + "\n")
    run(
        [
            *BULK,
            "clang",
            *PROBE_FLAGS,
            ARCH,
            "-I",
            tmp,
            "-I",
            forge.SHARED,
            ANCHOR[0],
            path,
            ANCHOR[2],
            "-o",
            target,
        ],
        check=True,
    )
    return digest(target.read_bytes())


@dataclass(frozen=True, slots=True)
class Server:
    generation: int
    part: str
    vl: int
    hz: int
    depth: int

    @property
    def instance(self) -> str:
        return f"c{self.generation + 4}g.medium"

    @property
    def anchor(self) -> str:
        return f"ash{self.generation + 4}-a"

    @property
    def lapse(self) -> str:
        return f"lapse{self.generation + 4}"

    def audit(self, path: Path, worker: str) -> None:
        meta = json.loads(
            path.with_suffix("").with_suffix(".metadata.json").read_text()
        )
        data = contents(path)
        if (
            meta["instance"] != self.instance
            or not re.fullmatch(
                rf"0x41,{self.part},[0-9]+, [-.0-9a-z_]+ {self.vl}", meta["cpu"]
            )
            or meta["sha256"] != worker
            or meta["rows"] + 1 != data.count(b"\n")
            or meta["samples_sha256"] != digest(data)
        ):
            raise ValueError(f"{path}: wrong processor, binary or sample digest")

    def calibration(self, pulse: bool = False) -> Calibration:
        name = self.lapse if pulse else self.anchor
        path = DATA / (name + ".tsv.gz")
        lock = json.loads((DATA / "mix.json").read_text())
        self.audit(path, lock["lapse" if pulse else "anchor"])
        c = read(path, LAPSE if pulse else None)
        if c.frequency != self.hz or c.length != self.vl or c.count_error > 1:
            raise ValueError(
                f"{path}: wrong clock, vector length or excess instructions"
            )
        return c


HOSTS = (
    Server(3, "0xd40", 32, 1050000000, 16),
    Server(4, "0xd4f", 16, 1000000000, 22),
    Server(5, "0xd84", 16, 1000000000, 24),
)


def inputs() -> dict[str, str]:
    return {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in ANCHOR} | {
        "tuples": digest(tuples().encode()),
        "pulse": digest("\n".join(p.body() for p in PULSES).encode()),
    }
