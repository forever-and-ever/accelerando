"""Recompute service estimates, counterexamples and paired Rust caller ratios."""

import gzip
import json
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
from statistics import geometric_mean, median

import column
import escort
import gears
import leads
import relay
import telemetry
import tide
import utf8bench as bench
import utf8proof
import wharf
from gate import EVIDENCE, check_axioms, lean
from utf8bench import MIB, PLAIN, Case
from validate import LIMIT

DATA = EVIDENCE / "utf8"
LOGS = {
    "otlp-generic": "x86-64",
    "otlp-native": "znver2",
    "matched-generic": "x86-64",
    "matched-native": "znver2",
}
COHORTS = (
    *LOGS,
    "wharf",
    "tide",
    "escort",
    "column",
    "brake",
    "faults",
    "gears",
    "leads",
    "relay",
    "islands",
    "reflux",
)
PAGES = ("ordinary", "huge")
CHAINS = (1, 2, 4, 8, 12, 16, 20, 24, 28, 32, 40, 48, 64)
BURSTS = (0, 1, 2, 4, 8, 12, 15, 16, 17, 20, 24, 28, 31, 32, 33, 40, 48, 49, 56, 64)
READERS = (
    "one",
    "two",
    "four",
    "eight",
    "dual",
    "quad",
    "search",
    "tap",
    "nta",
    *(f"lead{x}" for x in (8, 16, 24, 32, 48, 64, 96, 128)),
)


def frozen(name: str) -> str:
    data = gzip.decompress((DATA / f"{name}.tsv.gz").read_bytes())
    digests = json.loads((DATA / "samples.json").read_text())
    if sha256(data).hexdigest() != digests[name]:
        raise ValueError(f"changed UTF-8 observations: {name}")
    return data.decode("ascii")


def backing(cpu: str, policy: str, kib: str) -> int:
    pages = int(kib)
    if min(int(cpu), pages) < 0 or pages % 2048 or (policy == "ordinary" and pages):
        raise ValueError("unexpected CPU or page backing")
    return pages


def calibration(name: str) -> dict[tuple[str, str], float]:
    stat = {"channels": "chains", "burst": "scattered", "readers": "reader"}[name]
    header, *rows = frozen(name).splitlines()
    if (
        header.split()
        != f"cpu large huge_kib round {stat} lines cycles instructions ns".split()
    ):
        raise ValueError(f"{name}: bad columns")
    data: dict[tuple[str, str], dict[int, float]] = {}
    for row in rows:
        cpu, large, kib, r, arm, count, c, i, t = row.split("\t")
        policy = {"0": "ordinary", "1": "huge"}[large]
        backing(cpu, policy, kib)
        lines = int(count)
        if name == "channels":
            k = int(arm)
            if lines != (1 << 19) // k * k:
                raise ValueError("wrong chain length")
        elif name == "readers" and lines != 1 << 21:
            raise ValueError("wrong streaming length")
        if name == "burst":
            arm += ":" + count
        samples = data.setdefault((policy, arm), {})
        if int(r) in samples or min(int(c), int(i), int(t)) <= 0:
            raise ValueError(f"{name}: repeated or empty sample")
        samples[int(r)] = float(c) if name == "burst" else int(c) / lines
    expected, rounds = {
        "burst": ([f"{scatter}:{n}" for scatter in (0, 1) for n in BURSTS], 101),
        "readers": (list(READERS), 15),
        "channels": ([str(x) for x in CHAINS], 11),
    }[name]
    if data.keys() != {(p, a) for p in PAGES for a in expected} or any(
        v.keys() != set(range(rounds)) for v in data.values()
    ):
        raise ValueError(f"{name}: incomplete panel")
    return {k: median(v.values()) for k, v in data.items()}


@dataclass(frozen=True, slots=True)
class Estimate:
    latency: int
    channels: int
    reader: str
    pitch: float

    @property
    def pool(self) -> float:
        return self.latency / self.channels

    def lower(self, n: int) -> int:
        return self.latency * ((n + self.channels - 1) // self.channels)


def fit() -> dict[str, Estimate]:
    chase = calibration("channels")
    streams = calibration("readers")
    result = {}
    for page in PAGES:
        latency = round(chase[page, "1"])
        lanes = round(latency / min(chase[page, str(k)] for k in CHAINS))
        full, arm = min((streams[page, a], a) for a in READERS if a != "tap")
        result[page] = Estimate(latency, lanes, arm, full)
    return result


@dataclass(frozen=True, slots=True)
class Reading:
    cycles: int
    instructions: int
    ns: int


@dataclass(frozen=True, slots=True)
class Trial:
    case: Case
    calls: int
    data: dict[str, dict[int, Reading]]

    def cost(self, arm: str) -> float:
        return median(row.cycles for row in self.data[arm].values()) / self.calls

    def ratio(self, rival: str, our: str = "auto") -> float:
        return median(t.ns / self.data[our][r].ns for r, t in self.data[rival].items())


def parse(path: Path | None = None, *, name: str = "panel") -> dict[Case, Trial]:
    text = path.read_text() if path else frozen(name)
    header, *rows = text.splitlines()
    if header.split() != [
        "cpu",
        "task",
        "family",
        "n",
        "offset",
        "pages",
        "huge_kib",
        "round",
        "arm",
        "calls",
        "bytes",
        "cycles",
        "instructions",
        "ns",
    ]:
        raise ValueError("wrong validation columns")
    panel = {}
    cpus = set()
    for row in rows:
        cpu, task, family, n, off, policy, kib, r, arm, calls, size, c, i, t = (
            row.split("\t")
        )
        cpus.add(cpu)
        backing(cpu, policy, kib)
        case = Case(task, family, int(n), int(off), policy)
        fields = 1 if case.n else 128
        length = case.n or sum(9 + (j * 811) % 1031 for j in range(fields))
        cycles = max(2 * MIB // length, 512 // fields) if policy == "reuse" else 1
        if (int(calls), int(size)) != (fields * cycles, length * cycles):
            raise ValueError(f"wrong payload or invocation count: {case}")
        trial = panel.setdefault(case, Trial(case, int(calls), {}))
        samples = trial.data.setdefault(arm, {})
        if int(r) in samples or min(int(c), int(i), int(t)) <= 0:
            raise ValueError(f"repeated or empty sample: {row}")
        samples[int(r)] = Reading(int(c), int(i), int(t))
    if len(cpus) != 1 or panel.keys() != set(bench.cases()):
        raise ValueError("unexpected CPU mix or validation cases")
    for case, trial in panel.items():
        if trial.data.keys() != set(case.arms) or any(
            s.keys() != set(range(15)) for s in trial.data.values()
        ):
            raise ValueError(f"missing arm or round: {case}")
    return panel


def factor(a: float, b: float) -> float:
    return max(a / b, b / a)


def scores(
    panel: dict[Case, Trial], estimates: dict[str, Estimate]
) -> dict[str, dict[str, float]]:
    grades: dict[str, dict[str, float]] = {}
    for n in (8192, 16384, 20480):
        for family in PLAIN:
            trial = panel[Case("read", family, n)]
            grades.setdefault("hot strip", {})[f"{n} {family}"] = factor(
                trial.cost("raw"), 80 + 8 * (n // 64)
            )
            if family == "ascii":
                grades.setdefault("hot ASCII", {})[str(n)] = factor(
                    trial.cost("guard"), 8 * (n // 512) + 0.5
                )
    for page, fit in estimates.items():
        for family in PLAIN:
            n = 128 * MIB
            rate = panel[Case("read", family, n, pages=page)].cost("raw") / (n // 64)
            for name, estimate in (("chase fit", fit.pool), ("reader fit", fit.pitch)):
                grades.setdefault(name, {})[f"{page} {family}"] = factor(rate, estimate)
    return grades


def original(files: dict[str, str]) -> dict[str, str]:
    return {
        key.replace("evidence/utf8/v2/src/", "crates/utf8/src/").replace(
            "evidence/utf8/v3/src/", "crates/utf8/src/"
        ): value
        for key, value in files.items()
    }


def locked() -> None:
    manifest = json.loads((DATA / "freeze.json").read_text())
    dispatch = json.loads((DATA / "dispatch.json").read_text())
    driver = "crates/utf8/src/x86.rs"
    dual = json.loads((DATA / "dual.json").read_text())
    for key, archived in (
        (driver, "x86.v1.rs"),
        ("crates/utf8/src/basic.rs", "basic.v1.rs"),
    ):
        if (
            manifest["inputs"][key]
            != sha256((DATA / archived).read_bytes()).hexdigest()
        ):
            raise ValueError(f"original UTF-8 source changed: {key}")
    if json.loads((DATA / "tide.json").read_text())["inputs"] != original(
        tide.inputs()
    ):
        raise ValueError("offset panel changed after freeze")
    if json.loads((DATA / "escort.json").read_text())["inputs"] != original(
        escort.inputs()
    ):
        raise ValueError("matched calibration changed after freeze")
    arrow = json.loads((DATA / "column.json").read_text())
    if (
        arrow["inputs"]
        != original(
            {
                **column.inputs(),
                "tools/column.py": sha256(
                    (DATA / "v2/column.py").read_bytes()
                ).hexdigest(),
            }
        )
        or arrow["libraries"] != column.ARCHIVES
        or arrow["cases"] != sha256(column.panel().encode()).hexdigest()
    ):
        raise ValueError("Arrow experiment changed after freeze")
    brake = json.loads((DATA / "brake.json").read_text())
    if (
        brake["inputs"] != original(column.inputs(column.CURRENT))
        or brake["libraries"] != column.ARCHIVES
        or brake["cases"] != arrow["cases"]
    ):
        raise ValueError("checkpointed Arrow experiment changed after freeze")
    source = "crates/utf8/src/lib.rs"
    old = sha256((DATA / "dispatch.v1.rs").read_bytes()).hexdigest()
    if json.loads((DATA / "wharf.json").read_text())["inputs"] != original(
        wharf.inputs()
    ):
        raise ValueError("matched memory panel changed after freeze")
    if manifest["inputs"][source] != old:
        raise ValueError("original UTF-8 adapter changed")
    if (
        {**manifest["inputs"], source: dispatch["adapter"], **dual}
        != {
            **original(bench.inputs()),
            "crates/utf8/src/dual.S": sha256(tide.EXT.read_bytes()).hexdigest(),
        }
        or manifest["libraries"] != bench.rustbench.ARCHIVES
        or manifest["cases"] != sha256(bench.panel().encode()).hexdigest()
    ):
        raise ValueError("the UTF-8 forward test changed after freeze")


def compare(tmp: Path, path: Path | None = None, *, table: bool = False) -> bool:
    locked()
    estimates = fit()
    burst = calibration("burst")
    panel = parse(path)
    for page, estimate in estimates.items():
        print(
            f"{page}: {estimate.channels} channels × {estimate.latency} ticks, "
            f"{estimate.pool:.3f} cycles/line; {estimate.reader} {estimate.pitch:.3f}"
        )
        print(
            "  16 → 17 consecutive lines, measured / predicted: "
            + " → ".join(
                f"{burst[page, f'0:{n}']:.0f} / {estimate.lower(n)}" for n in (16, 17)
            )
        )
    misses = {}
    for name, stats in scores(panel, estimates).items():
        worst = max(stats, key=stats.__getitem__)
        missed = sum(v > LIMIT for v in stats.values())
        print(
            f"{name}: {missed}/{len(stats)} beyond {LIMIT}×; worst {stats[worst]:.3f}× ({worst})"
        )
        if missed:
            misses[name] = missed
    if path is None and misses != {"chase fit": 6, "reader fit": 2}:
        raise ValueError("archived UTF-8 falsifications changed")
    show_fields(panel, table, "forward" if path is None else "supplied")
    if path is None:
        show_fields(parse(name="adapt-panel"), table, "short ASCII")
        logs(tmp, table)
        pier(table=table)
        offsets(table=table)
        columns(table=table)
        columns(table=table, brake=True)
        gears.validate(frozen, table=table)
        lead_score(table=table)
        if not faults(table=table):
            raise ValueError("archived fault retirements changed")
    return not misses


def show_fields(panel: dict[Case, Trial], table: bool, label: str) -> None:
    print(label)
    if table:
        print(
            "task family bytes offset pages arm calls cycles/call insns/call ns/call wall/auto"
        )
        for case in bench.cases():
            trial = panel[case]
            for arm, samples in trial.data.items():
                instructions = (
                    median(v.instructions for v in samples.values()) / trial.calls
                )
                ns = median(v.ns for v in samples.values()) / trial.calls
                print(
                    case.row().strip(),
                    arm,
                    trial.calls,
                    f"{trial.cost(arm):.2f} {instructions:.2f} {ns:.2f} {trial.ratio(arm):.4f}",
                )
    print("128 rotating fields · wall time / Accelerando")
    for task in ("read", "merge", "decode"):
        t = panel[Case(task, "varied", 0, 5)]
        print(
            f"  {task}: std {t.ratio('std'):.3f}×  simdutf8::basic {t.ratio('basic'):.3f}×"
        )


def requests(
    target: str, prefix: str = "adapt", path: Path | None = None
) -> dict[Case, Trial]:
    text = path.read_text() if path else frozen(f"{prefix}-{target}")
    header, *rows = text.splitlines()
    if (
        header
        != "cpu\tbuild\ttask\tfamily\tn\tround\tarm\tcalls\tbytes\tcycles\tinstructions\tns"
    ):
        raise ValueError("wrong telemetry columns")
    data: dict[Case, Trial] = {}
    cpus = set()
    sizes = {}
    for row in rows:
        cpu, arch, task, family, n, r, arm, calls, size, c, i, t = row.split("\t")
        cpus.add(cpu)
        case = Case(task, family, int(n))
        group = (100 if family == "blend" else 12) * (8 if task == "read" else 1)
        count = int(calls)
        if count < 2 * group or count % group or arch != target or int(cpu) < 0:
            raise ValueError("wrong telemetry packet group")
        trial = data.setdefault(case, Trial(case, count, {}))
        if trial.calls != count or sizes.setdefault(case, int(size)) != int(size):
            raise ValueError(f"varying payload: {case}")
        samples = trial.data.setdefault(arm, {})
        if int(r) in samples or min(int(size), int(c), int(i), int(t)) <= 0:
            raise ValueError(f"repeated or empty packet measurement: {row}")
        samples[int(r)] = Reading(int(c), int(i), int(t))
    expected = {Case(task, "blend", 0) for task in ("read", "decode")}
    expected.update(
        Case(task, family, n)
        for task in ("read", "decode")
        for family in (*PLAIN, "early", "late")
        for n in (96, 384, 4096, 32768)
    )
    if data.keys() != expected or len(cpus) != 1:
        raise ValueError("wrong telemetry cells or CPU mix")
    for case, trial in data.items():
        if trial.data.keys() != bench.CALLS.keys() or any(
            v.keys() != set(range(15)) for v in trial.data.values()
        ):
            raise ValueError(f"incomplete telemetry cell: {case}")
    return data


def logs(tmp: Path, table: bool = False) -> None:
    lock = json.loads((DATA / "otlp.json").read_text())
    matched = json.loads((DATA / "matched.json").read_text())
    script = "tools/telemetry.py"
    if (
        matched["previous"] != sha256((DATA / "otlp.json").read_bytes()).hexdigest()
        or telemetry.inputs() != matched["inputs"]
        or {**lock["inputs"], script: matched["inputs"][script]} != matched["inputs"]
        or telemetry.ARCHIVES != lock["archives"]
    ):
        raise ValueError("telemetry worker changed after freeze")
    print("OTLP · paired wall time / Accelerando · std basic compat detail")
    cells = []
    for prefix, label in (
        ("otlp", "initial"),
        ("adapt", "short ASCII"),
        ("matched", "matched short ASCII"),
    ):
        print(label)
        for target in telemetry.TARGETS:
            data = requests(target, prefix)
            show_requests(target, data, table)
            if prefix == "adapt":
                cells.extend(
                    t
                    for c, t in data.items()
                    if c.task == "decode" and c.family != "blend"
                )
    underwrite(tmp, cells)
    print(
        "40-cell OTLP matrix · short ASCII only on our adapter · ≥1.04× fastest of std/basic/compat for ≤5% malformed requests"
    )


def show_requests(target: str, data: dict[Case, Trial], table: bool) -> None:
    for case, trial in data.items():
        if table or case.family == "blend":
            print(
                target,
                case.task,
                case.family,
                case.n,
                *(
                    f"{trial.ratio(tag):.3f}"
                    for tag in ("std", "basic", "compat", "detail")
                ),
            )


def quote(trial: Trial) -> str:
    # Exactly fifteen equal-work rounds: keep integer medians, never average ratios.
    def time(arm: str) -> int:
        return sorted(r.ns for r in trial.data[arm].values())[7]

    rival = min(time(a) for a in ("std", "basic", "compat"))
    g, b = (trial.calls, 0) if trial.case.family in PLAIN else (0, 19 * trial.calls)
    return f"⟨{time('auto')},{rival},{g},{b}⟩"


def underwrite(tmp: Path, cells: list[Trial]) -> None:
    source = tmp / "LogPrices.lean"
    source.write_text(
        "import Accelerando.Core.Underwrite\n"
        "namespace Accelerando.Underwrite\n"
        "def panel : List Row := [" + ",\n".join(map(quote, cells)) + "]\n"
        "theorem robust : Guarantee panel 104 100 :=\n"
        "  certify panel 104 100 6000 (by decide +kernel)\n"
        "#print axioms robust\n"
        "end Accelerando.Underwrite\n"
    )
    check_axioms(lean(source).splitlines(), ("Underwrite.robust",))


def readings(
    text: str, cells: set[tuple[str, int, str]], rounds: int = 15
) -> dict[tuple[str, int, str], dict[int, Reading]]:
    header, *rows = text.splitlines()
    if header.split() != [
        "cpu",
        "large",
        "huge_kib",
        "round",
        "arm",
        "lines",
        "cycles",
        "instructions",
        "ns",
    ]:
        raise ValueError("wrong matched reader columns")
    cpus = set()
    data: dict[tuple[str, int, str], dict[int, Reading]] = {}
    for row in rows:
        cpu, flag, pages, rd, arm, lines, c, i, t = row.split("\t")
        policy = {"0": "ordinary", "1": "huge"}[flag]
        backing(cpu, policy, pages)
        cpus.add(cpu)
        series = data.setdefault((policy, int(lines), arm), {})
        if int(rd) in series or min(int(c), int(i), int(t)) <= 0:
            raise ValueError("empty or duplicate reader sample")
        series[int(rd)] = Reading(int(c), int(i), int(t))
    if (
        len(cpus) != 1
        or data.keys() != cells
        or any(r.keys() != set(range(rounds)) for r in data.values())
    ):
        raise ValueError("incomplete matched reader experiment")
    return data


def pier(path: Path | None = None, *, table: bool = False) -> bool:
    locked()
    text = path.read_text() if path else frozen("wharf")
    mib = 1 << 14
    sizes = (96, 128, 192)
    entries = ("certified", *wharf.ARMS)
    readers = (
        "one",
        "four",
        "sixteen",
        "lead24",
        *(f"page{x}" for x in (0, 1, 2, 4, 8, 24)),
    )
    cells = {
        (p, n * mib, a) for p in PAGES for n in sizes for a in (*entries, *readers)
    }
    data = readings(text, cells)
    stream = calibration("readers")
    fit_by_page = fit()
    cuts = {}
    flags = 0
    if table:
        print("page MiB arm cycles/line ns/line")
    for p in PAGES:
        for n in sizes:
            costs = {}
            for arm in (*entries, *readers):
                group = data[p, n * mib, arm].values()
                costs[arm] = median(v.cycles for v in group) / (n * mib)
                if table:
                    ns = median(v.ns for v in group) / (n * mib)
                    print(p, n, arm, f"{costs[arm]:.3f} {ns:.3f}")
            who = min(readers, key=costs.__getitem__)
            flags += costs[who] < 9.5
            for arm in entries:
                name = "one" if arm == "blind" else "lead24"
                for method, price in (
                    ("two cuts", 10.0),
                    ("fastest", fit_by_page[p].pitch),
                    ("hint transfer", stream[p, name]),
                ):
                    if method == "hint transfer" and arm not in ("certified", "blind"):
                        continue
                    cuts.setdefault((arm, method), []).append(factor(costs[arm], price))
    print(f"matched readers · {flags}/6 best readers below 9.5 cycles/line")
    failures = {}
    for (arm, method), values in cuts.items():
        lost = sum(x > LIMIT for x in values)
        failures[arm, method] = lost
        print(f"  {arm} · {method}: {lost}/6 beyond {LIMIT}×; worst {max(values):.3f}×")
    if path is None and (
        flags != 3
        or failures["certified", "two cuts"] != 0
        or failures["certified", "hint transfer"] != 6
        or failures["blind", "two cuts"] != 6
    ):
        raise ValueError("archived service findings changed")
    return not flags and not any(failures.values())


def offsets(path: Path | None = None, *, table: bool = False) -> bool:
    locked()
    mib = 1 << 14
    sizes = [64 * mib + 8 * i for i in range(16)] + [128 * mib + 56]
    names = ("old", "standard", "shifted")
    laws = ("linear", "line", "page", "both")
    arms = [x + y for x in laws for y in ("", "+t", "+p", "+tp")]
    panels = ("supplied",) if path else ("offset", "tide1", "tide2")
    success = True
    for panel in panels:
        first = panel == "offset"
        cells = {(p, n, a) for p in PAGES for n in sizes for a in names}
        if not first:
            cells.update((p, n, "four") for p in PAGES for n in sizes)
            cells.update(
                (p, n * mib, a)
                for p in PAGES
                for n in (4, 128)
                for a in (*arms, "four")
            )
        data = readings(
            path.read_text() if path else frozen(panel), cells, 11 if first else 15
        )
        rate = {
            k: median(v.cycles for v in row.values()) / k[1] for k, row in data.items()
        }
        print(f"{panel} · old / two-front paired wall time · median cycles per line")
        for p in PAGES:
            speed = [
                median(
                    row.ns / data[p, n, "standard"][i].ns
                    for i, row in data[p, n, "old"].items()
                )
                for n in sizes
            ]
            wins = sum(t > 1 for t in speed)
            print(
                f"  {p}: {wins}/17 faster; median {median(speed):.3f}×, same offset at 128 MiB + 3584: {speed[-1]:.3f}×"
            )
            if table:
                for k, t in rate.items():
                    if k[0] == p:
                        print(panel, p, k[1] * 64, k[2], f"{t:.3f}")
            if first:
                continue
            for mode in ("", "+t"):
                linear = rate[p, 128 * mib, "linear" + mode]
                perm = rate[p, 128 * mib, "line" + mode]
                print(
                    f"  linear{mode} {linear:.3f}, permute within page {perm:.3f} ({factor(linear, perm):.3f}×)"
                )
                success &= factor(linear, perm) <= LIMIT
    if path is None and success:
        raise ValueError("archived order effect disappeared")
    return success


def transfer(
    path: Path | None = None, *, table: bool = False
) -> dict[str, dict[str, float]]:
    locked()
    sizes = (4096, (80 << 14) + 112, 96 << 14, (96 << 14) + 56)
    streams = ("s1", "s2", "s4", "s8", "s16")
    arms = ("bare", "pad", "vector", "bare2", "pad2", "vector2", *streams)
    cells = {(p, n, a) for p in PAGES for n in sizes for a in arms}
    panels = (
        [readings(path.read_text(), cells)]
        if path
        else [readings(frozen(f"escort{i}"), cells) for i in (1, 2)]
    )
    groups: dict[tuple[str, str], list[float]] = {}
    if table:
        print("launch policy bytes reader cycles/line ns/line")
    for launch, batch in enumerate(panels, 1):
        for (p, n, a), values in sorted(batch.items()):
            cost = median(row.cycles for row in values.values()) / n
            if n != sizes[0]:
                groups.setdefault((p, a), []).append(cost)
            if table:
                print(
                    launch,
                    p,
                    n * 64,
                    a,
                    f"{cost:.3f}",
                    f"{median(row.ns for row in values.values()) / n:.3f}",
                )
    pooled = {p: {a: median(groups[p, a]) for a in arms} for p in PAGES}
    for p, row in pooled.items():
        best = min(streams, key=row.__getitem__)
        row["best"] = row[best]
        print(
            f"{p} · one-front {row['pad']:.3f}, two-front {row['pad2']:.3f}, best plain XOR {best} {row[best]:.3f} cycles/line"
        )
    return pooled


def column_trials(
    text: str,
    cases: list[column.Cell] | None = None,
    arms: tuple[str, ...] = tuple(column.CALLS),
) -> dict[tuple[column.Cell, str], Trial]:
    cases = column.cases() if cases is None else cases
    header, *rows = text.splitlines()
    if (
        header
        != "cpu\tfamily\tbytes\twidth\toffset\tpages\trows\thuge_kib\ttask\tarm\tround\tcalls\tcycles\tinstructions\tns"
    ):
        raise ValueError("unexpected Arrow worker header")
    result = {}
    layout = {}
    groups = {(cell, task): set(arms) for cell in cases for task in ("array", "span")}
    groups.update(
        {(cell, "sensor"): set(column.READERS) for cell in cases if cell.streaming}
    )
    cpus = set()
    for row in rows:
        (
            cpu,
            family,
            n,
            width,
            offset,
            pages,
            size,
            kib,
            task,
            arm,
            rd,
            count,
            c,
            i,
            t,
        ) = row.split("\t")
        cpus.add(cpu)
        backing(cpu, pages, kib)
        cell = column.Cell(family, int(n), int(width), int(offset), pages)
        key = cell, task
        if (
            key not in groups
            or arm not in groups[key]
            or int(count) != max(1, 2097152 // cell.size)
            or min(int(size), int(c), int(i), int(t)) <= 0
            or layout.setdefault(cell, (size, kib)) != (size, kib)
        ):
            raise ValueError(f"unexpected or empty Arrow measurement: {row}")
        case = Case(task, family, cell.size, cell.offset, pages)
        group = result.setdefault(key, Trial(case, int(count), {})).data.setdefault(
            arm, {}
        )
        if int(rd) in group:
            raise ValueError("duplicate column reading")
        group[int(rd)] = Reading(int(c), int(i), int(t))
    if (
        len(cpus) != 1
        or result.keys() != groups.keys()
        or any(
            trial.data.keys() != groups[k]
            or any(series.keys() != set(range(15)) for series in trial.data.values())
            for k, trial in result.items()
        )
    ):
        raise ValueError("incomplete Arrow matrix")
    return result


def launch(text: str, readers: int) -> dict[tuple[column.Cell, str], Trial]:
    panel, trailer = text.rstrip().rsplit("\n", 1)
    tag, ns, *peers = trailer.split("\t")
    if tag != "relay" or int(ns) <= 0 or len(peers) != readers + 1:
        raise ValueError("bad pressure record")
    cpus, caches = set(), set()
    for i, row in enumerate(peers):
        cpu, cache, total = map(int, row.split(":"))
        if min(cpu, cache, total) < 0 or (total > 0) != bool(i) or total % (128 << 10):
            raise ValueError("bad reader count")
        if cpu in cpus or cache in caches:
            raise ValueError("shared CPU or L3")
        if not i and cpu != int(panel.split("\n", 2)[1].split("\t", 1)[0]):
            raise ValueError("unmatched measurement rank")
        cpus.add(cpu)
        caches.add(cache)
    return column_trials(panel, relay.CASES, relay.ARMS)


def lead_score(path: Path | None = None, *, table: bool = False) -> bool:
    passed = leads.validate(frozen, path, table=table)
    keys = [f"lead{s}{i}" for s in "ab" for i in range(len(leads.STATES))]
    records = path.read_text().split("state\t")[1:] if path else map(frozen, keys)
    cells: dict[tuple[str, int, int], list[int]] = {}
    for name, sample in zip(keys, records, strict=True):
        for row in sample.splitlines()[2:]:
            _, huge, size, _, _, arm, *values = row.split("\t")
            if arm == "twelve" and int(size) in gears.LONG:
                cells.setdefault((name, int(huge), int(size) // 64), []).append(
                    int(values[-3])
                )
    print("H = 12 · explicit hints · medians below the τ = 320 retirement floor")
    if table:
        print("entries sweep huge lines cycles/line floor/line transit-ceiling")
    for entries in (150, 224):
        turns = (entries - 22 + 72) // 73
        hits = [0, 0]
        totals = [0, 0]
        limits = []
        for (key, huge, q), samples in cells.items():
            if len(samples) != 11:
                raise ValueError("expected eleven H = 12 readings")
            spent = median(samples)
            split = q - 56 - (q - 56) // 2
            links = (split - 3) // (12 + turns)
            bound = links * (320 + 8) + 320
            index = int(not key.endswith("0"))
            hits[index] += spent < bound
            totals[index] += 1
            limit = (spent - 8 * links) // (links + 1)
            limits.append(limit)
            if table:
                print(
                    entries, key, huge, q, f"{spent / q:.3f}", f"{bound / q:.3f}", limit
                )
        print(
            f"{entries} entries · idle {hits[0]}/{totals[0]} · loaded {hits[1]}/{totals[1]} · common transit ≤{min(limits)} ticks"
        )
    return passed


def relay_score(path: Path | None = None, *, table: bool = False) -> bool:
    relay.locked()
    order = [(s, i) for s, seq in (("a", (0, 1, 2)), ("b", (2, 1, 0))) for i in seq]
    if path:
        header = "cpu\tfamily\t"
        sections = path.read_text().split(header)
        if sections.pop(0):
            raise ValueError("unexpected relay prefix")
        samples = {
            (s, i): launch(header + text, i)
            for (s, i), text in zip(order, sections, strict=True)
        }
    else:
        samples = {(s, i): launch(frozen(f"relay{s}{i}"), i) for s, i in order}

    rivals = ("stock", "basic", "compat", "cpp", "single")
    print("Arrow wall time: paired ratios to H=28 · worst loss vs either lead")
    options = []
    for name, h in relay.LEADS.items():
        sweeps = []
        worst = 0.0
        wins = 0
        for s in ("a", "b"):
            ratios = []
            for i in range(3):
                panel = samples[s, i]
                cells = []
                for c in relay.CASES:
                    trial = panel[c, "array"]
                    if table:
                        print(
                            s,
                            i,
                            h,
                            c.row(),
                            *(f"{trial.ratio(name, r):.4f}" for r in ("auto", *rivals)),
                        )
                    if c.streaming:
                        cells.append(trial.ratio(name))
                        worst = max(
                            worst,
                            *(trial.ratio(name, r) for r in relay.LEADS if r != name),
                        )
                        wins += all(trial.ratio(name, r) < 1 for r in rivals)
                ratios.append(geometric_mean(cells))
            sweeps.append(geometric_mean([ratios[0], *ratios]))
        if name != "auto" and max(sweeps) < 1 and worst <= 1.10:
            options.append((max(sweeps), h))
        print(
            f"  H={h}: {sweeps[0]:.4f} / {sweeps[1]:.4f} · {worst:.4f}× · beats all controls {wins}/72"
        )
    choice = min(options)[1] if options else 28
    print(
        f"Selected H={choice}. Reuse, offset and malformed controls excluded from selection."
    )
    return choice == utf8proof.DEFAULT


def columns(
    path: Path | None = None, *, table: bool = False, brake: bool = False
) -> bool:
    locked()
    prices = transfer()
    goal = "auto" if brake else "dense"
    rivals = [a for a in column.CALLS if a != goal]
    cohort = "brake" if brake else "column"
    panels = ("supplied",) if path else (cohort + "1", cohort + "2")
    passed = True
    for label in panels:
        data = column_trials(path.read_text() if path else frozen(label))
        errors: dict[str, list[float]] = {"one": [], "two": [], "paired": []}
        beaten = 0
        wins = 0
        for cell in column.cases():
            if not cell.streaming:
                continue
            wins += all(
                data[cell, "array"].ratio(a, goal) > 1
                for a in rivals
                if a not in ("auto", "dense")
            )
            q = cell.size // 64
            cost = data[cell, "span"].cost
            probe = data[cell, "sensor"].cost
            price = prices[cell.pages]
            errors["one"].append(factor(cost("single"), q * price["pad"]))
            errors["two"].append(factor(cost(goal), (q + 52) * price["pad2"]))
            errors["paired"].append(factor(cost(goal), (1 + 52 / q) * probe("pad2")))
            beaten += cost(goal) < q * price["best"]
        print(
            f"{label} · two-front below estimated rival price: {beaten}/{len(errors['two'])}"
        )
        print(
            f"  Whole columns faster than all external and single-front controls: {wins}/{len(errors['two'])}"
        )
        for name, values in errors.items():
            misses = sum(x > LIMIT for x in values)
            print(
                f"  {name}: {misses}/{len(values)} beyond {LIMIT}×, worst {max(values):.3f}×"
            )
            passed &= not misses
        print(
            f"  Arrow construction · median paired wall time / {goal} · {' '.join(rivals)}"
        )
        for policy in ("reuse", *PAGES):
            for family in (*column.TEXT, "early", "late"):
                ts = [
                    t
                    for (c, k), t in data.items()
                    if k == "array" and c.pages == policy and c.family == family
                ]
                if ts:
                    scores = [median(t.ratio(a, goal) for t in ts) for a in rivals]
                    print(" ", policy, family, *(f"{r:.3f}" for r in scores))
        if table:
            print(
                f"family bytes width offset pages task arm cycles/call ns/call wall/{goal}"
            )
            for (cell, task), trial in data.items():
                for arm, series in trial.data.items():
                    ns = median(x.ns for x in series.values()) / trial.calls
                    speed = "-" if task == "sensor" else f"{trial.ratio(arm, goal):.3f}"
                    print(
                        cell.row(), task, arm, f"{trial.cost(arm):.3f} {ns:.3f}", speed
                    )
    return passed


def fault_plan() -> dict[str, object]:
    src = utf8proof.HERE
    files = (src / "faults.c", src / "meter.h", src / "Faults.lean")
    return {
        "image": utf8proof.IMAGE,
        "inputs": {p.name: sha256(p.read_bytes()).hexdigest() for p in files},
        "predictions": json.loads(lean(src / "Faults.lean")),
    }


def faults(path: Path | None = None, *, table: bool = False) -> bool:
    plan = json.loads((DATA / "faults.json").read_text())
    if plan != fault_plan():
        raise ValueError("fault probe or formal predictions changed")
    rows = plan["predictions"]
    panel = readings(
        path.read_text() if path else frozen("faults"),
        {("ordinary", q, str(j)) for q, j, _, _ in rows},
        21,
    )
    misses = 0
    worst = 0.0
    if table:
        print("lines fault_line pairs predicted measured cycles ns")
    for q, j, k, expected in rows:
        samples = panel["ordinary", q, str(j)]
        start = panel["ordinary", q, "0"]
        observed = median(x.instructions for x in samples.values()) / 8
        zero = median(x.instructions for x in start.values()) / 8
        delta = expected - 117
        error = abs(observed - zero - delta)
        misses += error > max(8, delta / 10000)
        worst = max(worst, error)
        if table:
            ns = median(x.ns for x in samples.values()) / 8
            cycles = median(x.cycles for x in samples.values()) / 8
            print(
                q,
                j if j < q else "valid",
                k,
                expected,
                f"{observed - zero + 117:.2f} {cycles:.1f} {ns:.1f}",
            )
    print(
        f"Checkpoint exits · {misses}/{len(rows)} instruction deltas outside tolerance · maximum residual {worst:.3f}"
    )
    return not misses
