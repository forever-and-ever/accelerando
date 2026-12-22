"""Test a history predictor, distinct from the optimum under fresh service."""

import json
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from statistics import mean

import arbitration as arb
import cycles
from clockwork import digest
from gate import EVIDENCE, lean
from linked import Image

DATA = EVIDENCE / "recency"
TRIAL = ("knots-a", "knots-b")


def worker(path: Path, name: str) -> cycles.Roster:
    record = json.loads((DATA / "cohort.json").read_text())
    cases = arb.link(path, name)
    image = Image.read(path, machine=183)
    loops = dict.fromkeys(n.rsplit("_", 1)[0] for n in cases)
    signature = digest(b"".join(image.function(tag) for tag in loops))
    if record[name]["loops"] != signature or record["words"] != list(arb.WORDS):
        raise ValueError(f"{name}: changed loop bytes or placement sequence")
    return cases


def load(
    tmp: Path, name: str, samples: Path | None = None
) -> dict[str, cycles.Timings]:
    cases = worker(tmp / "recency", name)
    if samples is not None:
        return {samples.name: cycles.read(samples, cases)}
    tags = TRIAL if name == "knots" else (name + "-a",)
    record = json.loads((DATA / "cohort.json").read_text())
    cycles.replicas(DATA, tags, record[name]["elf"])
    return {
        tag: cycles.read(DATA / (tag + ".tsv.gz"), cases, recorded=True) for tag in tags
    }


def fifo(word: str, n: int) -> Fraction:
    """Exact rate on the cycle reached from empty, ignoring transient passes."""
    q = ""
    seen = {}
    misses = steps = 0
    while q not in seen:
        seen[q] = (misses, steps)
        for k in word:
            if k not in q:
                misses += 1
                q = (q + k)[-n:]
            steps += 1
    m, s = seen[q]
    return Fraction(misses - m, steps - s)


def models(tmp: Path) -> list[dict[str, Fraction]]:
    source = tmp / "Charges.lean"
    words = [list(arb.slots(w)) for w in arb.WORDS]
    caps = [8, 11, 12, 13, 16]
    source.write_text(
        "import Accelerando.Models.Recency\nopen Accelerando\n"
        f"def words : List (List Nat) := {words}\n"
        f"#eval words.map fun w => {caps}.map fun c => (Recency.recurring c w).length\n"
    )
    results = []
    for counts, w in zip(json.loads(lean(source)), arb.WORDS, strict=True):
        fractions = {
            f"LRU{c}": Fraction(m, len(w)) for m, c in zip(counts, caps, strict=True)
        }
        window = sum(
            k not in (w + w)[i + len(w) - 12 : i + len(w)] for i, k in enumerate(w)
        )
        results.append(
            fractions
            | {
                "window": Fraction(window, len(w)),
                "FIFO12": fifo(w, 12),
                "always": fractions["LRU12"],
                "never": Fraction(0),
            }
        )
    return results


@dataclass(frozen=True, slots=True)
class Row:
    label: str
    observed: Fraction
    forecast: dict[str, Fraction]

    def error(self, model: str) -> Fraction:
        return abs(self.forecast[model] - self.observed)

    @property
    def ratio(self) -> Fraction:
        q = self.observed / self.forecast["LRU12"]
        return max(q, 1 / q)


def compare(
    fit: cycles.Timings, observed: cycles.Timings, rates: list[dict[str, Fraction]]
) -> dict[str, list[Row]]:
    rows = {"clear": [], "collision": [], "paired": []}
    for i, frac in enumerate(rates):
        for section, k, label, offsets in (
            ("clear", "scalar", "000", arb.CLEAR),
            ("collision", "scalar", "222", [(0, 0, 0)]),
            ("paired", "stock", "000", [(2, 4, 0)]),
        ):
            hit = fit[f"{k}_12_{label}"]
            miss = fit[f"{k}_24_{label}"]
            for a, b, d in offsets:
                shares = d // 4 in (a // 4, b // 4)
                key = f"{k}_{i}_{a}{b}{d}"
                prediction = {
                    model: hit + (miss - hit) * p
                    if shares or model == "always"
                    else hit
                    for model, p in frac.items()
                }
                rows[section].append(Row(key, observed[key], prediction))
    if sum(map(len, rows.values())) != len(observed):
        raise ValueError("wrong number of comparisons")
    return rows


def score(rows: list[Row]) -> tuple[dict[str, Fraction], Row, bool]:
    mae = {model: mean(r.error(model) for r in rows) for model in rows[0].forecast}
    worst = max(rows, key=lambda r: r.ratio)
    passed = worst.ratio <= Fraction(103, 100) and all(
        mae["LRU12"] < e for m, e in mae.items() if m != "LRU12"
    )
    return mae, worst, passed


def run(tmp: Path, samples: Path | None, *, table: bool) -> bool:
    fit = load(tmp, "arbitrage")["arbitrage-a"]
    rates = models(tmp)
    passed = True
    for name, obs in load(tmp, "knots", samples).items():
        for section, rows in compare(fit, obs, rates).items():
            if table:
                print("word/phase\tobserved\tLRU12\tfactor")
                for r in rows:
                    print(
                        f"{r.label}\t{r.observed:.5f}\t{r.forecast['LRU12']:.5f}\t{r.ratio:.5f}"
                    )
            mae, worst, ok = score(rows)
            print(
                f"{name} {section} ({len(rows)}) worst {worst.ratio:.5f}× at {worst.label}; MAE {mae['LRU12']:.5f} cycles"
            )
            if section == "clear":
                print(
                    "  "
                    + " ".join(f"{m} {v:.5f}" for m, v in mae.items() if m != "LRU12")
                )
                passed &= ok
    print(
        f"Clear scalar: {'pass' if passed else 'miss'} (1.03× and least MAE); collision and paired are extrapolations."
    )
    return passed


def replay(tmp: Path) -> None:
    for name in ("arbl", "grouping", "rows", "reuse"):
        load(tmp, name)
    if not run(tmp, None, table=False):
        raise ValueError("frozen 12-line history result did not reproduce")
