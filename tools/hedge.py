"""One decision before the machine is known. Check the whole Pareto set."""

import json
from dataclasses import dataclass
from pathlib import Path
from subprocess import run
from typing import Any

import wordbench as bench
from arm import PROBE_FLAGS
from callers import Body
from clockwork import digest, matches
from contract import rules
from fold import ANVIL, TARGET
from gate import BULK, EVIDENCE, ROOT, check_axioms, lean
from linked import Image

DATA = EVIDENCE / "hedge"
SOURCE = ROOT / "kernels/fold/hedge.S"
POINTS = {"rake": (10, 12), "brace": (11, 11)}
CLOCKS = ("ports", "triad")
METHODS = (
    "accelerando_rake",
    "accelerando_brace",
    "accelerando",
    "plain",
    "scalar",
    "pair",
)
PROOFS = (
    *ANVIL,
    "Spur.Program.resist",
    "Spur.Expr.span",
    "Spur.Expr.pay",
    "Cone.Tree.kraft",
    "V3.Anvil.Hedge.incompatible",
    "V3.Anvil.collision",
    "V3.Anvil.pursuit",
    "Puncture.volume",
    "AArch64.Anvil.occupied",
    "V3.Anvil.crossing",
    "V3.Anvil.density",
    "V3.Anvil.majority",
    "Joint.Herald.causal",
    "V3.Anvil.blind",
    "V3.Anvil.four",
    "V3.Anvil.eighth",
    "V3.Anvil.Gallery.computed",
    "V3.Anvil.Gallery.ordered",
    "Spur.Expr.stake",
    "V3.Anvil.silence",
    "V3.Anvil.six",
    "V3.Anvil.four_targets",
    "V3.Anvil.Split.correct",
    "V3.Anvil.Split.calendar_valid",
    "Fold.Hedge.six",
    "Fold.Hedge.four_controls",
    "AArch64.Anvil.ransom.unique",
    "V3.Anvil.shelf",
    "V3.Anvil.Sale.demand",
    "V3.Anvil.seven",
    "Spur.Stake.charged",
    "V3.Anvil.Table.one",
    "V3.Anvil.Hedge.breach",
    "V3.Anvil.five",
    "Fold.Hedge.Frontier.spectrum",
    "Fold.Hedge.sum_spectrum",
    "Fold.Hedge.xor_spectrum",
    "Fold.Hedge.wide",
    "V3.Anvil.Gallery.optimal",
    "V3.Anvil.Gallery.reversal",
    "V3.Triple.booking",
    "Portfolio.choose",
    "Fold.Hedge.dispatch",
    "Fold.Hedge.Frontier.crossing",
    "Fold.Hedge.Frontier.pursuit",
    "Fold.Hedge.Frontier.prediction",
    "Fold.Hedge.Frontier.unbounded",
    "Fold.Hedge.Frontier.instant",
    "Fold.Hedge.optimal",
    "Fold.Hedge.choice",
    "Fold.Hedge.sum",
    "Fold.Hedge.xor",
    "Fold.Hedge.sum_use",
    "Fold.Hedge.xor_use",
    "Fold.Hedge.sum_delivery",
    "Fold.Hedge.xor_delivery",
    "Fold.Hedge.sum_advice",
    "Fold.Hedge.xor_advice",
)


def symbol(name: str, op: str) -> str:
    return f"accelerando_{name}_{op}16"


def cases() -> list[bench.Case]:
    return [
        bench.Case(op, 16, offset, mode, method)
        for mode in (False, True)
        for offset in range(0, 64 if mode else 72, 8)
        for op in bench.OPS
        for method in METHODS
    ]


def build(tmp: Path, bodies: dict[str, Body]) -> tuple[Path, dict[str, object]]:
    path = tmp / "hedge-worker"
    cells = cases()
    bench.build(tmp, path, bodies, cells=cells, extra=(SOURCE,))
    identity = bench.identity(path, bodies, cells=cells)
    identity["controls"] = {
        str(f.relative_to(ROOT)): digest(f.read_bytes())
        for f in (bench.SOURCE, bench.LAB / "pairs.S", bench.COMPILER)
    }
    return path, identity


@dataclass(frozen=True, slots=True)
class Seal:
    result: dict[str, Any]
    bodies: dict[str, Body]

    def forecast(self) -> dict[str, Any]:
        return {
            name: {
                "sha256": self.result["symbols"][name]["sha256"],
                "ticks": [s["ticks"] for s in row["even"].values()],
                "receipts": digest(json.dumps(row, sort_keys=True).encode()),
            }
            for name, row in self.result["schedules"].items()
        }

    def replay(self) -> None:
        if self.forecast() != json.loads((DATA / "forecast.json").read_text()):
            raise ValueError("machine trade-off or linked kernel changed")

    def worker(self, tmp: Path) -> Path:
        path, record = build(tmp, self.bodies)
        if record != json.loads((DATA / "cohort.json").read_text()):
            raise ValueError("hedge caller or candidate changed")
        return path

    def report(self) -> None:
        print("Sum and XOR · 16 words · independent deadlines, same AAPCS64 function")
        for name, (ports, triad) in POINTS.items():
            print(f"{name:6s} {ports} ticks on ports, {triad} on triad-v1")
        print("Same frontier for completion and speculative first use.")
        print("Minimax: time 11 (Brace) · ratio 12/11 (Rake) · regret 1 (tie)")
        if "external" in self.result:
            print("matched: " + ", ".join(self.result["external"]))


def certify(tmp: Path, path: Path | None = None) -> Seal:
    elf = tmp / "Hedge"
    run(
        [
            *BULK,
            "clang",
            *PROBE_FLAGS,
            "-Wl,-e,accelerando_rake_sum16",
            SOURCE,
            bench.SOURCE,
            bench.LAB / "pairs.S",
            "-o",
            elf,
        ],
        check=True,
    )
    image = Image.read(elf, machine=183)
    controls = bench.controls()
    bodies = {
        c.symbol: controls[c.symbol]
        if c.symbol in controls
        else Body(c.symbol, image.function(c.symbol))
        for c in cases()
        if not c.offset and not c.independent
    }
    symbols = {}
    proof = [
        "import Accelerando.Results.Fold.Receipt",
        "import Accelerando.Results.Fold.Ordeal",
        "namespace Accelerando.Fold.Hedge",
        "set_option maxRecDepth 16384",
        "set_option maxHeartbeats 32000000",
    ]
    outputs = []
    for op in bench.OPS:
        names = [symbol(tag, op) for tag in POINTS]
        for name in names:
            code = bodies[name].code
            if len(code) != 240:
                raise ValueError(f"{name}: expected 240 bytes")
            symbols[name] = {
                "hex": code.hex(),
                "size": len(code),
                "sha256": digest(code),
            }
            proof.append(f"def {name} : List Nat := {list(code)}")
            outputs.append(f"Receipt.hedge .{op} {name}")
        proof.append(
            f"theorem {op} : Frontier .{op} {names[0]} {names[1]} := optimal (by decide +kernel) (by decide +kernel)"
        )
        proof.extend(
            [
                f"theorem {op}_use (w h : Nat) (mem : (w,h) ∈ envelope) :",
                f"    ∀ u v, Usable .{op} h w u v ↔ (10 ≤ u ∧ 12 ≤ v) ∨ (11 ≤ u ∧ 11 ≤ v) :=",
                f"  {op}.instant mem",
                f"theorem {op}_delivery :",
                f"    ∀ u v, Streaming .{op} u v ↔ (10 ≤ u ∧ 12 ≤ v) ∨ (11 ≤ u ∧ 11 ≤ v) :=",
                f"  {op}.crossing",
                f"theorem {op}_advice :",
                f"    (∀ u v, Predicted .{op} 7 3 3 u v ↔ (10 ≤ u ∧ 12 ≤ v) ∨ (11 ≤ u ∧ 11 ≤ v)) ∧",
                f"    (∀ u v, Predicted .{op} 1 31 3 u v ↔ (10 ≤ u ∧ 12 ≤ v) ∨ (11 ≤ u ∧ 11 ≤ v)) :=",
                f"  {op}.unbounded",
                f"theorem {op}_spectrum (w : Nat) (width : 4 ≤ w) (u v : Nat) :",
                f"    Together .{op} (V3.Anvil.Aperture w) u v ↔ spectrum w u v :=",
                f"  {op}.spectrum width u v",
            ]
        )
    proof.extend(f"#print axioms Accelerando.{p}" for p in PROOFS)
    proof.append("#eval IO.println (Lean.toJson [" + ",".join(outputs) + "]).compress")
    proof.append("end Accelerando.Fold.Hedge")
    f = tmp / "Hedge.lean"
    f.write_text("\n".join(proof) + "\n")
    *lines, out = lean(f).splitlines()
    schedules = {}
    for name, arms in zip(symbols, json.loads(out), strict=True):
        expected = POINTS[name.split("_")[1]]
        for schedule in arms:
            if any(
                not schedule[k] or schedule[k]["ticks"] != d
                for k, d in zip(CLOCKS, expected, strict=True)
            ):
                raise ValueError(f"{name}: failed causal schedule audit")
        schedules[name] = {
            side: {k: a[k] for k in CLOCKS}
            for side, a in zip(("even", "odd"), arms, strict=True)
        }
    for op in bench.OPS:
        a, b = (bodies[symbol(name, op)].code for name in POINTS)
        if any(a[i : i + 48] != b[i : i + 48] for i in (4, 128)):
            raise ValueError("load sequences differ")
    result = {
        "contract": "Accelerando.AArch64.Harvest.contract",
        "abi": "AAPCS64 / Linux",
        "scope": "function",
        "models": [TARGET + "/anvil-v2/ports", TARGET + "/triad-v1"],
        "competitors": "Accelerando.Fold.Hedge.Feasible",
        "optimality": ["Accelerando.Fold.Hedge.sum", "Accelerando.Fold.Hedge.xor"],
        "rules": rules("Simultaneous deadlines", "AAPCS64"),
        "contract_sha256": digest((ROOT / "semantics.md").read_bytes()),
        "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "frontier": POINTS,
        "assumptions": [
            "A single implementation and entry state. The clocks may assign different schedules.",
            "Rivals execute in Anvil: unbounded registers, compare-select, two-level vector jobs, binary forks and read-only input.",
            "Completion charges all jobs; first use only needs the value and predicted return. Other A64 forms need separate justification.",
            "The linked functions run from a cold scoreboard with four hot instructions presented per tick, including a predicted pointer test.",
        ],
        "first_use": {
            "model": TARGET + "/flight-v1",
            "competitors": "Accelerando.Fold.Hedge.Usable",
            "theorems": [
                "Accelerando.Fold.Hedge.sum_use",
                "Accelerando.Fold.Hedge.xor_use",
            ],
            "controls_and_hint_values": [[2, 8], [3, 4], [4, 2], [5, 1]],
            "deadline": "result ready, predicted return delivered, back end may finish later",
        },
        "shared_front": {
            "model": TARGET + "/passage-v1",
            "competitors": "Accelerando.Fold.Hedge.Streaming",
            "theorems": [
                "Accelerando.Fold.Hedge.sum_delivery",
                "Accelerando.Fold.Hedge.xor_delivery",
            ],
            "delivery": "Four instructions per tick through the predicted return; three hint bits per gate.",
        },
        "prediction": {
            "model": TARGET + "/herald-v1",
            "competitors": "Accelerando.Fold.Hedge.Predicted",
            "theorems": [
                "Accelerando.Fold.Hedge.sum_advice",
                "Accelerando.Fold.Hedge.xor_advice",
            ],
            "feedback": "Three bits per tick from tick five, no width bound.",
            "hint_bits_and_advice": [[3, 3], [1, 31]],
        },
        "countermodel": {
            "model": TARGET + "/aperture-v1",
            "theorems": [
                "Accelerando.Fold.Hedge.sum_spectrum",
                "Accelerando.Fold.Hedge.xor_spectrum",
            ],
            "width_four_or_five": POINTS,
            "minimum": "floor(72 / width) for width >= 7",
            "width_six": {
                "theorem": "Accelerando.Fold.Hedge.six",
                "frontier": [10, 11],
                "strategy": "31 branch outcomes and 11 three-bit hints",
            },
            "example": {"width": 10, "first_use": 7, "witness_finish": 577},
            "scope": "Register machine, perfect prediction, no separate target cap. Linked optima only at widths 4–5.",
        },
        "symbols": symbols,
        "schedules": schedules,
        "axioms": check_axioms(lines, PROOFS),
    }
    if path is not None:
        result["external"] = matches(path, symbols, tuple(symbols))
    return Seal(result, bodies)
