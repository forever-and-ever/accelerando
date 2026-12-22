"""Intervene on issue pressure and hint reach at fixed validator address order."""

import itertools
import json
import math
from collections.abc import Callable
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
from statistics import geometric_mean, median

import column
import escort
import utf8proof as proof
from gate import EVIDENCE, ROOT

DATA = EVIDENCE / "utf8"
MIB = 1 << 20
CACHE = 256 << 10
TRAIN = ((0, 0), (1, 60), (2, 90))
TEST = ((1, 15), (1, 100), (2, 65), (2, 100))


@dataclass(frozen=True)
class Delay:
    lead: int = 28
    nops: int = 0
    multiplies: int = 0

    @property
    def symbol(self) -> str:
        if self == Delay():
            return "gear"
        return f"h{self.lead}_n{self.nops}_m{self.multiplies}"

    def wire(self, source: str) -> str:
        if "r11" in source or self.multiplies and self.nops:
            raise ValueError("expected a spare scratch register and one delay")
        text = source.replace("pad_one", self.symbol)
        if self.lead != 28:
            warm = ",".join(map(str, range(29)))
            text = text.replace(
                ".irp k," + warm, ".irp k," + ",".join(map(str, range(self.lead + 1)))
            )
            text = text.replace("1856", str(64 * (self.lead + 1))).replace(
                "1792", str(64 * self.lead)
            )
        if self.multiplies:
            text = text.replace(".Lpair64:", "    mov r11d, 7\n.Lpair64:")
        lag = "    nop\n" * self.nops + "    imul r11, r11, 3\n" * self.multiplies
        return text.replace(".Lmore:\n", ".Lmore:\n" + lag)


DELAYS = (
    Delay(),
    *(Delay(nops=n) for n in (20, 48, 80, 128, 176)),
    *(Delay(multiplies=n) for n in (6, 8, 11, 14)),
    *(Delay(h) for h in (12, 16, 20, 24)),
    Delay(12, nops=128),
    Delay(12, multiplies=11),
)
PAIRED = {d.symbol: d for d in DELAYS}
ARMS = (*PAIRED, "one")
VALIDATORS = ("single", "brake")


def inputs() -> dict[str, object]:
    return {
        "image": proof.IMAGE,
        "sources": {
            str(f.relative_to(ROOT)): sha256(f.read_bytes()).hexdigest()
            for f in (
                Path(__file__),
                ROOT / "tools/column.py",
                ROOT / "tools/escort.py",
                *[
                    proof.HERE / name
                    for name in ("gears.c", "meter.h", "counter.c", "column.c")
                ],
            )
        },
        "train": list(map(list, TRAIN)),
        "test": list(map(list, TEST)),
    }


def roster() -> str:
    decls = [f"extern reader {name}_dual;" for name in PAIRED]
    decls.append("static const struct arm sweep[]={")
    decls.extend(f'{{"{name}",{name}_dual,pair}},' for name in PAIRED)
    return "\n".join(
        decls
        + [
            '{"one",gear,one},',
            '{"single",accelerando_utf8,single},',
            '{"brake",accelerando_utf8_brake,brake},',
            "};",
            "static const size_t width=sizeof sweep/sizeof *sweep;",
            "",
        ]
    )


def build(tmp: Path, out: Path, code: bytes) -> None:
    src = column.sensor(
        (proof.CURRENT / "avx2.S").read_text(),
        (proof.CURRENT / "brake.S").read_text(),
        brake=True,
    )
    (tmp / "gears.inc").write_text(roster())
    sources = [proof.HERE / "column.c"]
    for lag in DELAYS:
        unit = tmp / (lag.symbol + ".S")
        unit.write_text(lag.wire(src))
        sources.append(unit)
    proof.assemble(tmp, out, code, "gears.c", tuple(sources))
    if escort.accesses(out, proof.RAW) != escort.accesses(out, "gear"):
        raise ValueError("single-front sequence changed")
    base = escort.accesses(out, proof.BRAKE)
    warm = base.index("prefetcht0 BYTE PTR [rdi]")
    for name, lag in PAIRED.items():
        trace = escort.accesses(out, name + "_dual")
        counts = trace.count("imul r11,r11,0x3")
        clean = [op for op in trace if not op.startswith(("imul r11,", "mov r11d,"))]
        expected = base[: warm + 2 * (1 + lag.lead)] + base[warm + 58 :]
        expected = [
            op.replace("0x740", hex(64 * (lag.lead + 1))).replace(
                "0x700", hex(64 * lag.lead)
            )
            for op in expected
        ]
        if counts != lag.multiplies or clean != expected:
            raise ValueError(f"inconsistent access order in {name}")


def locked() -> dict[str, object]:
    frozen = json.loads((DATA / "gear-plan.json").read_text())
    if inputs() != frozen["plan"]:
        raise ValueError("gear sweep changed after freeze")
    return json.loads((DATA / "gear-fit.json").read_text())


@dataclass(frozen=True)
class Point:
    before: float
    after: float
    four: float
    cost: float


@dataclass(frozen=True)
class Frame:
    state: int
    huge: int
    size: int
    arm: str

    @property
    def geometry(self) -> str:
        return f"{'huge' if self.huge else 'ordinary'}+{self.size % MIB}"

    @property
    def pair(self) -> bool:
        return self.arm not in ("single", "one")

    @property
    def price(self) -> str:
        return self.geometry + ("/pair" if self.pair else "/one")


@dataclass(frozen=True)
class Batch:
    state: int
    data: dict[Frame, list[Point]]
    bandwidth: tuple[float, ...]


LONG = (64 * MIB, 64 * MIB + 3584)


def parse(text: str, state: int) -> Batch:
    ident, header, *rows = text.splitlines()
    prefix, s, *placement = ident.split("\t")
    peers = (TRAIN + TEST)[state][0]
    ids = [tuple(map(int, p.split(":"))) for p in placement]
    if (
        prefix != "state"
        or int(s) != state
        or len(ids) != peers + 1
        or any(
            len(col) != peers + 1 or min(col) < 0
            for col in [{cpu for cpu, _ in ids}, {l3 for _, l3 in ids}]
        )
    ):
        raise ValueError("invalid load state or placement")
    if header.split() != [
        "round",
        "huge",
        "bytes",
        "kib",
        "short_kib",
        "arm",
        "four",
        "before",
        "after",
        "peer1",
        "peer2",
        "elapsed",
        "cycles",
        "instructions",
        "ns",
    ]:
        raise ValueError("invalid gear columns")
    versions = ARMS if state < len(TRAIN) else (*ARMS, *VALIDATORS)
    groups: dict[Frame, dict[int, Point]] = {
        Frame(state, h, n, a): {}
        for h, n in [(0, CACHE), *((h, n) for n in LONG for h in (0, 1))]
        for a in versions
    }
    loaded = [0, 0]
    duration = 0
    layout = {}
    for row in rows:
        rd, h, n, kib, sk, arm, f, b, a, l, r, t, c, i, w = row.split("\t")
        cell = Frame(state, int(h), int(n), arm)
        short = cell.size == CACHE
        cycles, insns, ns, dt = int(c), int(i), int(w), int(t)
        probes = int(b), int(a), int(f)
        backing = int(kib), int(sk)
        demand = [int(l), int(r)]
        if (
            cell not in groups
            or int(rd) in groups[cell]
            or min(cycles, insns, ns) <= 0
            or dt < ns
            or min(demand) < 0
            or any(demand[peers:])
            or any(u < 0 or u % 2048 or (not cell.huge and u) for u in backing)
            or layout.setdefault((h, n), backing) != backing
            or (any(probes) if short else min(probes) <= 0)
        ):
            raise ValueError(f"invalid gear row: {row}")
        if not short:
            duration += dt
            loaded[0] += demand[0]
            loaded[1] += demand[1]
        lines = (8 * MIB + cell.size % MIB) // 64
        groups[cell][int(rd)] = Point(
            probes[0] / lines,
            probes[1] / lines,
            probes[2] / lines,
            cycles / (cell.size // 64) / (16 if short else 1),
        )
    if any(set(m) != set(range(11)) for m in groups.values()) or not all(
        loaded[:peers]
    ):
        raise ValueError("incomplete sweep or absent pressure")
    return Batch(
        state,
        {k: [m[i] for i in range(11)] for k, m in groups.items()},
        tuple(n / duration for n in loaded[:peers]),
    )


def centre(rows: list[Point]) -> Point:
    return Point(
        median(r.before for r in rows),
        median(r.after for r in rows),
        median(r.four for r in rows),
        median(r.cost for r in rows),
    )


@dataclass(frozen=True)
class Fit:
    gap: dict[str, float]
    scale: dict[str, float]
    stripes: dict[str, float]
    transit: int

    def estimate(
        self,
        cell: Frame,
        x: Point,
        *,
        stripes: bool = False,
        transit: int | None = None,
    ) -> float:
        p = (
            self.stripes[cell.price] * x.four
            if stripes
            else self.scale[cell.price] * x.before
        )
        t = self.transit if transit is None else transit
        hint = t / (2 * PAIRED.get(cell.arm, Delay()).lead) if cell.pair else 0.0
        return max(p, self.gap[cell.arm], hint)


def train(batches: list[Batch]) -> Fit:
    warm: dict[str, list[float]] = {}
    ratios: dict[str, list[float]] = {}
    stripes: dict[str, list[float]] = {}
    lead = []
    if [x.state for x in batches] != list(range(len(TRAIN))):
        raise ValueError("unexpected training states")
    for batch in batches:
        for cell, group in batch.data.items():
            sample = centre(group)
            if cell.size == CACHE:
                warm.setdefault(cell.arm, []).append(sample.cost)
            elif cell.arm in ("gear", "one"):
                ratios.setdefault(cell.price, []).append(sample.cost / sample.before)
                stripes.setdefault(cell.price, []).append(sample.cost / sample.four)
            if cell.size != CACHE and cell.arm in PAIRED:
                delay = PAIRED[cell.arm]
                if not delay.nops and not delay.multiplies:
                    lead.append((cell, sample))
    gap = {arm: median(v) for arm, v in warm.items()}
    gap.update(single=9.0, brake=8.0)
    scale = {k: median(v) for k, v in ratios.items()}
    four = {k: median(v) for k, v in stripes.items()}

    def loss(transit: int) -> float:
        f = Fit(gap, scale, four, transit)
        return math.fsum(
            abs(math.log(f.estimate(cell, s) / s.cost)) for cell, s in lead
        )

    return Fit(gap, scale, four, min(range(601), key=loss))


def miss(x: float, y: float) -> float:
    return max(x / y, y / x)


def spread(values: list[float]) -> float:
    return max(values) / min(values)


def report(fit: Fit, held: list[Batch], *, table: bool = False) -> bool:
    passed = True
    print(f"Gear sweep · effective transit {fit.transit} · cycles/64 B")
    if table:
        print("state geometry arm observed g lead predicted four before after")
    for name, arms in [("sweep", ARMS), *((a, (a,)) for a in VALIDATORS)]:
        cells = [
            (c, rows)
            for b in held
            for c, rows in b.data.items()
            if c.size != CACHE and c.arm in arms
        ]
        costs = [centre(rows).cost for _, rows in cells]
        constant = math.sqrt(min(costs) * max(costs))
        per: dict[str, list[float]] = {}
        errors: dict[str, list[float]] = {}
        previous = []
        leading = []
        for c, rows in cells:
            x = centre(rows)
            per.setdefault(c.geometry, []).append(x.cost)
            estimates = {
                "model": fit.estimate(c, x),
                "fixed": fit.estimate(c, x, transit=320),
                "zero": fit.estimate(c, x, transit=0),
                "constant": constant,
                "stripes": fit.estimate(c, x, stripes=True),
            }
            for k, v in estimates.items():
                errors.setdefault(k, []).append(miss(x.cost, v))
            for last, current in itertools.pairwise(rows):
                previous.append(miss(last.cost, current.cost))
                leading.append(miss(fit.estimate(c, current), current.cost))
            if table:
                print(
                    c.state,
                    c.geometry,
                    c.arm,
                    f"{x.cost:.3f} {fit.gap[c.arm]:.3f}",
                    PAIRED.get(c.arm, Delay()).lead if c.pair else "-",
                    f"{estimates['model']:.3f} {estimates['stripes']:.3f} {x.before:.3f} {x.after:.3f}",
                )
        means = {k: geometric_mean(v) for k, v in errors.items()}
        main = errors["model"]
        misses = sum(x > 1.10 for x in main)
        passed &= not misses
        print(
            f"{name} · {misses}/{len(cells)} beyond 1.10× · mean/worst symmetric factors"
        )
        print(
            "  "
            + " ".join(f"{k} {means[k]:.3f}/{max(v):.3f}" for k, v in errors.items())
        )
        if name != "sweep":
            span = min(map(spread, per.values()))
            fresh, stale = geometric_mean(leading), geometric_mean(previous)
            passed &= (
                span >= 1.5
                and means["model"] < min(means["constant"], means["stripes"])
                and fresh < stale
            )
            print(
                f"  minimum range {span:.2f}× · per-round leading {fresh:.3f} previous {stale:.3f}"
            )
    return passed


def validate(
    read: Callable[[str], str], path: Path | None = None, *, table: bool = False
) -> bool:
    training = [parse(read(f"gear{i}"), i) for i in range(len(TRAIN))]
    fit = train(training)
    frozen = locked()
    if frozen["fit"] != vars(fit):
        raise ValueError("gear prices changed after freeze")
    if path:
        trials = ["state\t" + p for p in path.read_text().split("state\t")[1:]]
    else:
        trials = [read(f"gear{i}") for i in range(len(TRAIN), len(TRAIN + TEST))]
    held = [parse(s, j) for j, s in enumerate(trials, len(TRAIN))]
    if len(held) != len(TEST):
        raise ValueError("supply all held-out states in order")
    for sample in [*training, *held]:
        print(
            f"Load {sample.state} · co-reader GB/s:",
            *(f"{v:.2f}" for v in sample.bandwidth),
        )
    return report(fit, held, table=table)
