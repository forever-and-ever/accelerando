"""Find pairs that no predictor on the selected features can fit."""

from collections import defaultdict
from collections.abc import Hashable
from dataclasses import dataclass
from fractions import Fraction
from math import sqrt
from pathlib import Path

from gate import EVIDENCE, lean
from linked import Image
from lower import Event, linked_trace
from validate import Cases, batch_cycles


@dataclass(frozen=True, slots=True)
class Pair:
    fast: str
    slow: str
    lo: int
    hi: int

    @property
    def ratio(self) -> Fraction:
        return Fraction(self.hi, self.lo)


def widest[K: Hashable](features: dict[str, K], counts: dict[str, int]) -> Pair:
    groups: dict[K, list[str]] = defaultdict(list)
    for name, key in features.items():
        groups[key].append(name)

    def extremes(names: list[str]) -> Pair:
        fast = min(names, key=counts.__getitem__)
        slow = max(names, key=counts.__getitem__)
        return Pair(fast, slow, counts[fast], counts[slow])

    return max(map(extremes, groups.values()), key=lambda pair: pair.ratio)


def traffic(trace: tuple[Event, ...]) -> tuple[int, ...]:
    return (
        sum(e.reads for e in trace),
        sum(e.writes for e in trace),
        sum(e.writes for e in trace if e.indexed),
        sum(e.writes for e in trace if not e.indexed and not e.vectorOperand),
        sum(1 for e in trace if e.reads and e.writes),
    )


def diagnose(tmp: Path, image: Image, cases: Cases) -> None:
    counts = batch_cycles(EVIDENCE / "holdout.tsv", set(cases))
    traces = {n: tuple(linked_trace(image, n)) for n in cases}
    ledger = {
        n: traffic(t) for n, t in traces.items() if cases[n].cohort != "diagnostic"
    }
    rmw = {n: k for n, k in ledger.items() if k[-1]}
    proofs = ["import Accelerando.Validation.Collision", "open Accelerando.Validation"]
    for label, pair in (
        ("traffic", widest(ledger, counts)),
        ("traffic, RMW only", widest(rmw, counts)),
        ("body, both SSE entry states", widest(traces, counts)),
    ):
        if pair.ratio <= Fraction(36, 25):
            raise ValueError(f"{label}: no 1.2× obstruction")
        proofs.append(f"""example (d n : Nat) (pos : d > 0) :
  ¬ (Fits 6 5 n (d * {pair.lo}) ∧ Fits 6 5 n (d * {pair.hi})) :=
  incompatible (by decide +kernel) pos n""")
        print(
            f"{label}: {pair.fast} / {pair.slow}  {float(pair.ratio):.4f}× apart  error floor {sqrt(pair.ratio):.4f}×"
        )
    source = tmp / "Conflicts.lean"
    source.write_text("\n".join(proofs) + "\n")
    lean(source)
