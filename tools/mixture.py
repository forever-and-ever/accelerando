"""Prove frequency cutoffs for the archived whole-array medians."""

from math import lcm
from pathlib import Path

import islands
import relay
import utf8study as study
from gate import check_axioms, lean
from utf8proof import HERE

CONTROLS = ("stock", "basic", "compat", "cpp", "twelve")


def timings(a: study.Trial, b: study.Trial, arm: str) -> tuple[str, int, int]:
    x, y = ([r.ns for r in t.data[arm].values()] for t in (a, b))
    m, n = sorted(x)[7], sorted(y)[7]
    return f"⟨{m},{n},{x},{y}⟩", min(m, n), max(m, n)


def cutoff(loss: int, gain: int) -> str:
    if not loss:
        return "all"
    if gain < loss:
        return "none"
    return f"{gain // loss}:1"


def audit(tmp: Path) -> None:
    cases = islands.cells(islands.locked())
    left, right = (
        study.column_trials(study.frozen(k), cases, relay.ARMS)
        for k in ("islanda", "islandb")
    )
    pairs = [(left[c, "array"], right[c, "array"]) for c in cases]
    scale = lcm(*(a.calls for a, _ in pairs))
    source = [(HERE / "Mixture.lean").read_text(), "namespace Accelerando.Arrow"]
    facts: list[str] = []
    results = {}
    for arm in CONTROLS:
        data = []
        prices = []
        for i, (a, b) in enumerate(pairs):
            if a.calls != b.calls:
                raise ValueError("unmatched calls")
            us, _, high = timings(a, b, "auto")
            them, low, _ = timings(a, b, arm)
            data.append(f"⟨{i},{a.calls},{us},{them}⟩")
            unit = scale // a.calls
            prices.append((unit * high, unit * low))

        rows = f"rows_{arm}"
        name = f"full_{arm}"
        source.extend(
            (
                f"def {rows} : List Row := [" + ",\n".join(data) + "]",
                f"theorem {name} : valid {scale} {rows} := by decide +kernel",
            )
        )
        facts.append(name)
        results[arm] = []
        for p, q in ((1, 1), (20, 19)):
            delta = [p * high - q * low for high, low in prices]
            loss = sum(max(d, 0) for d in delta)
            gain = sum(max(-d, 0) for d in delta)
            theorem = f"limit_{arm}_{p}"
            source.extend(
                (
                    f"theorem {theorem} {{lo hi : Nat}} (h : lo ≤ hi) (pos : 0 < hi) :",
                    f"    Robust {rows} (Row.cost {scale}) (Row.price {scale}) {p} {q} lo hi ↔",
                    f"    hi*{loss} ≤ lo*{gain} := limit (by decide +kernel) h pos",
                )
            )
            facts.append(theorem)
            results[arm].append(cutoff(loss, gain))
    source.extend(f"#print axioms {name}" for name in facts)
    source.append("end Accelerando.Arrow")
    path = tmp / "Workload.lean"
    path.write_text("\n".join(source) + "\n")
    check_axioms(
        lean(path).replace("\n ", " ").splitlines(),
        tuple(f"Arrow.{name}" for name in facts),
    )
    print("Array · worst launch medians · maximum integer frequency spread")
    print("  control  no slower   ≥5% less time")
    for arm, (even, save) in results.items():
        print(f"  {arm:7}  {even:9}   {save}")
