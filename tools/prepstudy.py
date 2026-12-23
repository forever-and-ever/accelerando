"""Score the frozen prep64 experiments without selecting a favorable guest."""

import csv
import io
import json
from collections.abc import Iterable
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from pathlib import Path

from cycles import identity
from gate import ROOT
from prepbench import CUTS, MASKS, split
from series import contents

DATA = ROOT / "evidence/prep"
HEADER = [
    "pitch",
    "offset",
    "round",
    "name",
    "calls",
    "ns",
    "cycles",
    "instructions",
    "enabled",
    "running",
]
HOT = (64, "0")
PITCHES = (HOT, (128, "0"), (1920, "0"), (1920, "13"), (3840, "0"))
PRIMARY = (*PITCHES, (1920, "frame"))
PLANES = (HOT, (64, "1024"))
BASE = ["regular", "bilin", "clang", "prep", "guard", "group1", "group4", "group8"]
PANEL = [*BASE, "sheet", "trail", "lace", "clot", "first", "odd", "even", "split"]
DRILL = [
    *PANEL,
    "gulp",
    "spit",
    "feast",
    "clmul",
    "zipper",
    *(
        "probe_" + u
        for u in [
            "anvil",
            "ballast",
            "freight",
            "husk",
            "huskx",
            "huskq",
            "ferry",
            "weld",
            "berth",
        ]
    ),
]
FORECAST = {
    "group1": 1154,
    "prep": 1058,
    "group4": 1010,
    "group8": 986,
    "first": 1090,
    "odd": 1186,
    "even": 1186,
    "split": 1314,
}
SEEN = {0, 1, 0x55, 0xAA, 0xFF}
PROTOCOL = {
    "panel": "protocol",
    "teeth": "teeth",
    "pressure": "pressure",
    "cross": "cross",
    "reverse": "cross",
    "cut": "cut",
}
COHORTS = tuple(PROTOCOL)
type Layout = tuple[int, str]


@dataclass(frozen=True, slots=True)
class Total:
    calls: int
    cycles: int
    ns: int

    def error(self, ticks: int) -> Fraction:
        predicted = self.calls * ticks
        return Fraction(max(predicted, self.cycles), min(predicted, self.cycles))

    def advantage(self, slower: Total) -> Fraction:
        """Speedup over the other arm, taking the weaker of the two clocks."""
        return min(
            Fraction(slower.cycles * self.calls, self.cycles * slower.calls),
            Fraction(slower.ns * self.calls, self.ns * slower.calls),
        )


type Panel = dict[Layout, dict[str, Total]]


def roster(cohort: str) -> tuple[tuple[Layout, ...], list[str], int, int]:
    match cohort:
        case "p0":
            return PITCHES, BASE, 6, 131072
        case "panel":
            return PRIMARY, PANEL, 6, 131072
        case "pressure":
            return (HOT,), DRILL, 6, 131072
        case "teeth":
            return PLANES, list(map(str, range(256))), 7, 32768
        case "cross" | "reverse":
            return PLANES, list(map(str, range(32))), 7, 131072
        case "cut":
            return PLANES, list(map(str, range(len(CUTS) * len(MASKS) + 2))), 7, 131072
        case _:
            raise ValueError(f"unknown prep cohort {cohort}")


def retired(cohort: str, name: str) -> int | None:
    if cohort == "cut":
        form, mask = divmod(int(name), len(MASKS))
        if form == len(CUTS):
            return 1186
        extra = (0, 0, 0, -20, -4, 8, 8, 8)[form]
        return 1059 + 32 * (MASKS[mask].bit_count() + extra)
    if cohort == "teeth":
        return 1058 + 32 * int(name).bit_count()
    if cohort in ("cross", "reverse"):
        return 1186
    return FORECAST.get(name)


def read(path: Path, cohort: str, *, archived: bool = False) -> Panel:
    layouts, names, rounds, calls = roster(cohort)
    data = contents(path)
    rows = csv.reader(io.StringIO(data.decode("ascii")), delimiter="\t")
    if next(rows, None) != HEADER:
        raise ValueError(f"{path}: expected prep64 counters")
    expected = len(layouts) * len(names) * rounds
    if archived:
        identity(path, data, expected)
        if cohort != "p0":
            meta = json.loads(
                path.with_suffix("").with_suffix(".metadata.json").read_text()
            )
            protocol = (DATA / f"{PROTOCOL[cohort]}.md").read_text()
            if cohort in {"cross", "reverse"}:
                direction = "B" if cohort == "reverse" else "A"
                protocol = next(
                    line
                    for line in protocol.splitlines()
                    if line.startswith(f"| {direction} |")
                )
            if meta["sha256"] not in protocol:
                raise ValueError(f"{path}: wrong worker for {cohort}")
    groups: dict[tuple[Layout, str], list[tuple[int, int]]] = {
        (l, name): [] for l in layouts for name in names
    }
    for pitch, offset, r, name, n, ns, cy, ins, enabled, running in rows:
        group = groups.get(((int(pitch), offset), name))
        count = retired(cohort, name)
        if (
            group is None
            or int(r) != len(group)
            or int(n) != calls
            or min(int(ns), int(cy), int(running), int(ins)) <= 0
            or enabled != running
            or (
                archived
                and count is not None
                and not 0 <= int(ins) - (count + 12) * calls < 256
            )
        ):
            raise ValueError(f"{path}: invalid {pitch}:{offset}/{name} round {r}")
        group.append((int(cy), int(ns)))
    panel: Panel = {l: {} for l in layouts}
    for (layout, name), group in groups.items():
        if len(group) != rounds:
            raise ValueError(f"{path}: missing or extra windows for {layout}/{name}")
        cycles, elapsed = zip(*group, strict=True)
        panel[layout][name] = Total(rounds * calls, sum(cycles), sum(elapsed))
    return panel


def archive(cohort: str) -> dict[str, Panel]:
    if cohort in ("p0", "pressure"):
        return {cohort: read(DATA / f"{cohort}.tsv", cohort, archived=True)}
    if cohort == "panel":
        return {
            guest: read(DATA / f"{guest}.tsv", cohort, archived=True) for guest in "abc"
        }
    if cohort == "cut":
        return {
            guest: read(DATA / f"cut-{guest}.tsv", cohort, archived=True)
            for guest in "abc"
        }
    if cohort == "teeth":
        return {
            guest: read(DATA / f"teeth-{guest}.tsv.gz", cohort, archived=True)
            for guest in "abc"
        }
    return {
        guest: read(
            DATA / f"cross-{guest}.tsv",
            "reverse" if guest in "bc" else "cross",
            archived=True,
        )
        for guest in "abcd"
    }


def comparison(vms: dict[str, Panel]) -> set[str]:
    return {
        arm
        for arm in PANEL
        if all(
            panel[HOT][arm].advantage(panel[HOT]["prep"]) > Fraction(11, 10)
            for panel in vms.values()
        )
    }


def ties(vms: dict[str, Panel]) -> tuple[Fraction, int, int, Layout]:
    def trials() -> Iterable[tuple[Fraction, int, int, Layout]]:
        for offset in PLANES:
            for count in range(1, 8):
                peers = [i for i in range(256) if i.bit_count() == count]
                for a, b in product(peers, repeat=2):
                    if a != b:
                        yield (
                            min(
                                panel[offset][str(a)].advantage(panel[offset][str(b)])
                                for panel in vms.values()
                            ),
                            a,
                            b,
                            offset,
                        )

    return max(trials())


type Pair = tuple[Total, Total]


def cut_cells(vms: dict[str, Panel], form: str, mask: int) -> list[Total]:
    if form == "anchor":
        i = len(MASKS) * len(CUTS) + (0x55, 0xC6).index(mask)
    else:
        i = len(MASKS) * CUTS.index(form) + MASKS.index(mask)
    return [panel[layout][str(i)] for panel in vms.values() for layout in PLANES]


def cut_deltas(vms: dict[str, Panel], form: str, a: int, b: int) -> list[Fraction]:
    return [
        Fraction(x.cycles, x.calls) - Fraction(y.cycles, y.calls)
        for x, y in zip(cut_cells(vms, form, a), cut_cells(vms, form, b), strict=True)
    ]


def padding() -> list[Pair]:
    vms = archive("cut")
    base = cut_cells(vms, "original", 0xC6)
    return [
        pair
        for form in ("before", "after")
        for pair in zip(cut_cells(vms, form, 0xC6), base, strict=True)
    ]


def isolation(vms: dict[str, Panel], *, display: bool) -> dict[str, tuple[str, ...]]:
    outcomes = {}
    for form in ("anchor", *CUTS):
        tests = [(0xC6, 0x55)]
        if form != "anchor":
            tests.append((0x7F, 0xFF))
        labels = []
        if display:
            print(f"{form:10}", end="")
        for a, b in tests:
            delta = cut_deltas(vms, form, a, b)
            label = (
                "present"
                if min(delta) >= 64
                else "gone"
                if max(map(abs, delta)) <= 16
                else "unresolved"
            )
            labels.append(label)
            if display:
                print(
                    f"  {a:02x}−{b:02x} {float(min(delta)):+.1f}…{float(max(delta)):+.1f} {label}",
                    end="",
                )
        if display:
            print()
        outcomes[form] = tuple(labels)
    return outcomes


def crossed_guest(guest: str, panel: Panel) -> list[Pair]:
    start = int(guest in "bc")
    return [
        (arms[str(i)], arms[str(i ^ 1)])
        for arms in panel.values()
        for i in range(start, 32, 2)
    ]


def crossed(vms: dict[str, Panel]) -> tuple[list[Pair], list[Pair]]:
    aligned = [
        pair for guest, panel in vms.items() for pair in crossed_guest(guest, panel)
    ]
    same_pc = []
    for (a, b), layout, i in product((("a", "b"), ("d", "c")), PLANES, range(32)):
        fast, slow = (a, b) if split(i, False) == 0x55 else (b, a)
        same_pc.append((vms[fast][layout][str(i)], vms[slow][layout][str(i)]))
    return aligned, same_pc


def forecast(panel: Panel) -> tuple[Fraction, Fraction]:
    return (
        max(panel[l]["0"].error(288) for l in PLANES),
        max(
            panel[l][str(i)].error(288 + 8 * i.bit_count())
            for l in PLANES
            for i in range(256)
            if i not in SEEN
        ),
    )


def validate(cohort: str, samples: Path | None, *, table: bool) -> bool:
    vms = {"new": read(samples, cohort)} if samples else archive(cohort)
    passed = True
    for guest, panel in vms.items():
        if table or cohort == "pressure":
            print("guest pitch offset arm cycles/call ns/call")
            for (pitch, offset), arms in panel.items():
                for name, x in arms.items():
                    print(
                        guest,
                        pitch,
                        offset,
                        name,
                        f"{x.cycles / x.calls:.3f}",
                        f"{x.ns / x.calls:.3f}",
                    )
        if cohort == "panel":
            prep = panel[HOT]["prep"]
            error = max(panel[HOT][arm].error(256) for arm in FORECAST)
            print(
                f"{guest} · {prep.cycles / prep.calls:.2f} cycles (target ≤270), cast-v1 worst {float(error):.3f}× (target ≤1.20×)"
            )
            passed &= prep.cycles <= 270 * prep.calls and error <= Fraction(6, 5)
        elif cohort == "teeth":
            ref, estimate = forecast(panel)
            print(
                f"{guest} · kiln-v1 worst: certified reference {float(ref):.3f}×, unseen work estimates {float(estimate):.3f}×"
            )
            passed &= max(ref, estimate) <= Fraction(6, 5)
        elif cohort in ("cross", "reverse"):
            backwards = guest in "bc" if not samples else cohort == "reverse"
            weakest = min(
                arms[str(i)].advantage(arms[str(i ^ 1)])
                for arms in panel.values()
                for i in range(int(backwards), 32, 2)
            )
            print(
                f"{guest} · 55/c6 minimum across both clocks, alignments and data offsets: {float(weakest):.4f}×"
            )
            passed &= weakest > Fraction(11, 10)
    if cohort == "cut":
        print("User cycle differences per block")
        outcomes = isolation(vms, display=True)
        return (
            outcomes["anchor"] == ("present",)
            and outcomes["original"] == outcomes["detached"] == ("present", "present")
            and outcomes["integer"] == outcomes["stores"] == ("gone", "gone")
        )
    if not samples:
        if cohort == "panel":
            print(
                "Rivals over 1.10× on both clocks on all three guests:",
                ", ".join(sorted(comparison(vms))) or "none",
            )
        elif cohort == "teeth":
            gap, a, b, layout = ties(vms)
            print(
                f"Selected equal-count pair {a:02x}/{b:02x} at offset {layout[1]}: ≥{float(gap):.4f}×"
            )
        elif cohort in ("cross", "reverse"):
            weakest = min(f.advantage(s) for f, s in crossed(vms)[1])
            print(
                f"Matched virtual addresses across guests: minimum {float(weakest):.4f}×"
            )
    return passed


def replay() -> list[Pair]:
    """Reject mixed cohorts, lost counterexamples and stale site data."""
    archive("p0")
    confirmed = archive("panel")
    drill = archive("pressure")["pressure"][HOT]
    teeth = archive("teeth")
    order = archive("cross")
    cuts = isolation(archive("cut"), display=False)
    if not (
        cuts["anchor"] == ("present",)
        and cuts["original"]
        == cuts["detached"]
        == cuts["fixed"]
        == ("present", "present")
        and cuts["integer"] == cuts["stores"] == ("gone", "present")
    ):
        raise ValueError("expected only the equal-count gap to vanish without shifts")
    if comparison(confirmed) or any(
        v[HOT]["prep"].error(256) <= Fraction(6, 5) for v in confirmed.values()
    ):
        raise ValueError(
            "expected missed rate and clock targets but no qualifying defeat"
        )
    ballast = drill["probe_ballast"]
    if ballast.cycles >= 300 * ballast.calls:
        raise ValueError("expected ballast to contradict the shared issue limit")
    for vm in teeth.values():
        ref, estimate = forecast(vm)
        if not ref <= Fraction(6, 5) < estimate:
            raise ValueError("expected reference and work-only forecasts to diverge")
    gap, faster, slower, layout = ties(teeth)
    if (faster, slower, layout) != (0x55, 0xC6, HOT) or gap <= Fraction(133, 100):
        raise ValueError("store-order selection differs from the frozen crossover")
    aligned, same = crossed(order)
    return aligned + same


def download() -> str:
    output = io.StringIO()
    writer = csv.writer(output, lineterminator="\n")
    writer.writerow(
        ["experiment", "guest", "pitch", "offset", "arm", "calls", "user_cycles", "ns"]
    )
    for test in ["panel", "teeth", "cross", "pressure", "cut"]:
        for guest, vm in archive(test).items():
            for (pitch, offset), arms in vm.items():
                for arm, total in arms.items():
                    writer.writerow(
                        [
                            test,
                            guest,
                            pitch,
                            offset,
                            arm,
                            total.calls,
                            total.cycles,
                            total.ns,
                        ]
                    )
    return output.getvalue()
