"""Exact deadlines for one function under three hidden phases, with and without replay."""

import json
from dataclasses import dataclass
from pathlib import Path
from subprocess import run
from typing import Any

from arm import PROBE_FLAGS
from callers import Body
from clockwork import digest, matches
from contract import rules
from fold import TARGET
from gate import BULK, EVIDENCE, ROOT, check_axioms, lean
from linked import Image
from wordbench import OPS

DATA = EVIDENCE / "turn"
LAB = ROOT / "calibration/turn"
SOURCE = ROOT / "kernels/fold/turn.S"
ROTOR = "rotor-v1"
DIRECT = "rotor-direct"
WHEEL = ("prime", "trim0", "trim1", "trim2")
SILENT = ("hush", "jam")
POINTS = WHEEL + SILENT
PROOFS = (
    "Words.shuffled",
    "Words.recovers",
    "AArch64.Harvest.evaluate_body",
    "Fold.verified",
    "Fold.Translate.image",
    "AArch64.Anvil.correct",
    "AArch64.Anvil.Once.unique",
    "AArch64.Anvil.Once.result",
    "AArch64.Anvil.barrier",
    "Spur.Program.subset",
    "Spur.Expr.span",
    "Census.Density.union",
    "V3.Anvil.execute",
    "V3.Rotor.settle",
    "V3.Rotor.terms",
    "V3.Rotor.cut",
    "V3.Carousel.causal",
    "V3.Carousel.grants",
    "Turn.pure",
    "Turn.sprint",
    "Turn.economy",
    "Turn.rare",
    "Turn.commonInput",
    "Turn.reflect",
    "Turn.lower",
    "Turn.checked",
    "Turn.Proof.fastest",
    "Turn.Proof.waste",
    "Turn.Proof.direct",
    "Turn.Sweep.exact",
    *(
        f"Turn.{op}_{claim}"
        for op in OPS
        for claim in (
            "sweep",
            "fastest",
            "frontier",
            "hush",
            "jam",
            "knockout",
        )
    ),
)


def symbol(tree: str, op: str) -> str:
    return f"accelerando_{tree}_{op}14"


def theorems(op: str) -> list[str]:
    x, a, b, c = (symbol(k, op) for k in WHEEL)
    return [
        f"theorem {op}_sweep : Sweep .{op} {x} (trims {a} {b} {c}) :=",
        "  sweep (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)",
        f"theorem {op}_fastest (d : Deadline) :",
        f"    possible V3.Rotor.wheel .{op} d ↔ ∀ a, 10 ≤ d a := {op}_sweep.prime.fastest d",
        f"theorem {op}_frontier (d : Deadline) (r : Nat) :",
        f"    feasible V3.Rotor.wheel .{op} d r ↔ frontier d r := {op}_sweep.exact d r",
        *(
            f"theorem {op}_{k} : Proof V3.Rotor.silent .{op} {symbol(k, op)} peak 14 := checked (by decide +kernel)"
            for k in SILENT
        ),
        f"theorem {op}_knockout (d : Deadline) (r : Nat) :",
        f"    feasible V3.Rotor.silent .{op} d r ↔ (∀ a, 10 ≤ d a) ∧ 14 ≤ r := {op}_hush.direct d r",
    ]


@dataclass(frozen=True, slots=True)
class Seal:
    result: dict[str, Any]
    bodies: dict[str, Body]

    def forecast(self) -> dict[str, object]:
        return {
            k: {
                "sha256": digest(self.bodies[k].code),
                "audit": digest(json.dumps(row, sort_keys=True).encode()),
                "slots": row["slots"],
                **{
                    model: [p["schedule"]["ticks"] for p in row[model]["phases"]]
                    for model in (ROTOR, DIRECT)
                },
            }
            for k, row in self.result["schedules"].items()
        }

    def replay(self) -> None:
        if self.forecast() != json.loads((DATA / "forecast.json").read_text()):
            raise ValueError("phase, capacity or body changed")

    def report(self) -> None:
        print("14-word sum and XOR · one AAPCS64 function per point")
        print("rotor-v1      15 slots at 10/10/10 or 14 at any rotation of 11/10/10")
        print("rotor-direct  14 slots at 10/10/10")
        print(
            "At ten ticks, sealed reads need ≥15 slots on ≥1023/1024 of all records under rotor-v1."
        )
        if "external" in self.result:
            print("matched: " + ", ".join(self.result["external"]))


def certify(tmp: Path, path: Path | None = None) -> Seal:
    linked = tmp / "Turn"
    run(
        [
            *BULK,
            "clang",
            *PROBE_FLAGS,
            "-Wl,-e,accelerando_prime_sum14",
            SOURCE,
            "-o",
            linked,
        ],
        check=True,
    )
    image = Image.read(linked, machine=183)
    bodies = {}
    proof = [
        "import Accelerando.Results.Turn.Receipt",
        "namespace Accelerando.Turn",
        "set_option maxRecDepth 16384",
        "set_option maxHeartbeats 32000000",
    ]
    receipts = []
    for op in OPS:
        for tree in POINTS:
            name = symbol(tree, op)
            code = image.function(name)
            bodies[name] = Body(name, code)
            proof.append(f"def {name} : List Nat := {list(code)}")
            receipts.append(f"receipt .{op} {name}")
        proof.extend(theorems(op))
    proof.extend(f"#print axioms Accelerando.{p}" for p in PROOFS)
    proof.append("#eval IO.println (Lean.toJson [" + ",".join(receipts) + "]).compress")
    proof.append("end Accelerando.Turn")
    f = tmp / "Turn.lean"
    f.write_text("\n".join(proof) + "\n")
    *lines, out = lean(f).splitlines()
    schedules = dict(zip(bodies, json.loads(out), strict=True))
    for k, v in schedules.items():
        for law in (ROTOR, DIRECT):
            if not v or len(v[law]["phases"]) != 3 or not all(v[law]["phases"]):
                raise ValueError(f"{k}: missing {law} schedule")
    symbols = {
        k: {"hex": b.code.hex(), "size": len(b.code), "sha256": digest(b.code)}
        for k, b in bodies.items()
    }
    result = {
        "abi": "AAPCS64 / Linux",
        "scope": "function",
        "contract": "Accelerando.AArch64.Harvest.contract",
        "rules": rules("Phase and traffic", "AAPCS64"),
        "models": [f"{TARGET}/{model}" for model in (ROTOR, DIRECT)],
        "competitors": {
            "time": "Accelerando.Turn.possible",
            "tradeoff": "Accelerando.Turn.feasible",
        },
        "optimality": [
            f"Accelerando.Turn.{op}_{goal}"
            for op in OPS
            for goal in ("fastest", "frontier", "knockout")
        ],
        "assumptions": [
            "Fixed entry, full Anvil register machine. Hidden phase, independent schedules. Traffic counts eight-byte read capacity.",
            "Only the traffic exclusion requires sealed reads; adaptive selection is unrestricted.",
            "A different ISA projection must justify its own instruction semantics, accounting and observation boundary.",
        ],
        "symbols": symbols,
        "schedules": schedules,
        "axioms": check_axioms(lines, PROOFS),
    }
    if path is not None:
        result["external"] = matches(path, symbols, tuple(symbols))
    return Seal(result, bodies)
