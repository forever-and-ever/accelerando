"""Bind all integer widening theorems to their linked SVE bodies."""

import json
from dataclasses import dataclass
from pathlib import Path
from subprocess import run
from typing import Any

from arm import PROBE_FLAGS
from clockwork import digest, executable, matches
from contract import rules
from fold import TARGET
from gate import BULK, ROOT, check_axioms, lean

MODEL = f"{TARGET}/cast-v1"
LIB = ROOT / "crates/widen/src"


@dataclass(frozen=True, slots=True)
class Pair:
    source: int
    dest: int
    signed: bool

    @property
    def tag(self) -> str:
        return f"{'i' if self.signed else 'u'}{self.source}_{self.dest}"

    @property
    def symbol(self) -> str:
        return f"accelerando_{self.tag}"

    @property
    def mode(self) -> str:
        width = {8: "b", 16: "h", 32: "s", 64: "d"}
        return f"⟨.{width[self.source]}{width[self.dest]},{str(self.signed).lower()}⟩"


PAIRS = tuple(
    Pair(a, b, sign)
    for b in (16, 32, 64)
    for a in (8, 16, 32)
    if a < b
    for sign in (False, True)
)
PROOFS = (
    "ISA.Cursor.Runs.unique",
    "AArch64.Extend.restores",
    "Widen.Slice.machine",
    "Widen.checked",
    "Widen.erase",
    "Widen.executed",
    "Widen.correct",
    "Dirty.sector",
    "Dirty.flat",
    "Widen.Slice.dirty",
    "Widen.mandatory",
    "V3.Conveyor.written",
    "Widen.lower",
    "Widen.loose",
    "Joint.Voucher.join",
    "Joint.Scoreboard.queue",
    "Widen.Calendar.funded",
    "Widen.Calendar.verified",
    "Widen.repeats",
    "Widen.optimal",
    "Joint.Batch.project",
    "Joint.Service.Stage.prefixPlan",
    "Joint.Service.Stage.Valid.started",
    "Joint.Service.floor",
    "Joint.Service.Stage.duel",
    "Joint.Service.Stage.Contest.tenth",
    "Widen.limit",
    "Widen.mixed",
    "Widen.causal",
    "Widen.ordered",
    "Widen.bounded",
    "Widen.tenth",
    *(f"Widen.linked_{pair.tag}" for pair in PAIRS),
)


@dataclass(frozen=True, slots=True)
class Seal:
    result: dict[str, Any]
    bodies: dict[str, bytes]

    def report(self) -> None:
        print("Widen · 12 × 240 bytes · AAPCS64 + SVE · natural alignment")
        print("Q = ceil(((dst mod 16) + output bytes) / 16) ≥ 26")
        print("cast-v1 · optimal worst-case interval Q/2 ticks · any source")
        print("Ordered delivery · ≤11 ticks behind any rival · ≤1.10× at Q ≥ 219")
        print("Rivals: all correct Widen.Accounts paths; A64 projection assumed.")
        if self.result["external"]:
            print("matched: " + ", ".join(self.result["external"]))


def certify(tmp: Path, path: Path | None = None) -> Seal:
    exe = tmp / "Widen"
    run(
        [
            *BULK,
            "clang",
            *PROBE_FLAGS,
            f"-Wl,-e,{PAIRS[0].symbol}",
            LIB / "widen.S",
            "-o",
            exe,
        ],
        check=True,
    )
    image = executable(exe)
    bodies = {p.symbol: image.function(p.symbol) for p in PAIRS}
    proof = [
        "import Accelerando.Results.Widen.Receipt",
        "namespace Accelerando.Widen",
        "set_option maxRecDepth 16384",
        "set_option maxHeartbeats 6400000",
    ]
    for p in PAIRS:
        proof += [
            f"def {p.symbol} : List Nat := {list(bodies[p.symbol])}",
            f"theorem linked_{p.tag} (x : Slice) (shape : x.mode = {p.mode}) :",
            f"    Frontier x {p.symbol} := by",
            f"  rw [show {p.symbol} = program {p.mode} by decide +kernel,← shape]",
            "  exact optimal x",
        ]
    proof += [
        *(f"#print axioms Accelerando.{key}" for key in PROOFS),
        "#eval IO.println receipt.compress",
        "end Accelerando.Widen",
    ]
    source = tmp / "Widen.lean"
    source.write_text("\n".join(proof) + "\n")
    *facts, calendar = lean(source).splitlines()
    symbols = {
        name: {"hex": code.hex(), "size": len(code), "sha256": digest(code)}
        for name, code in bodies.items()
    }
    result = {
        "model": MODEL,
        "abi": "AAPCS64 / Linux + SVE",
        "scope": "function",
        "contract": "Accelerando.Widen.contract",
        "rules": rules("Widening function", "AAPCS64"),
        "contract_sha256": digest((ROOT / "semantics.md").read_bytes()),
        "competitors": "Accelerando.Widen.Accounts",
        "optimality": {p.symbol: f"Accelerando.Widen.linked_{p.tag}" for p in PAIRS},
        "workload": "Independent calls. Worst old destination at any source and placement.",
        "interval": "Q/2 ticks; Q aligned 16-byte destination sectors",
        "queue": "Each ordered release prefix: D to D+11 ticks. Retire at dispatch+13, ≤130 in flight.",
        "assumptions": [
            "A64 encodings implement the stated effects including SVE inactive lanes.",
            "All rivals pay for changed output sectors. The weaker flat rule loses at most one store.",
            "Hot code and data, 16-byte SVE, perfect path prediction. No caller price.",
        ],
        "symbols": symbols,
        "external": matches(path, symbols, tuple(bodies)) if path is not None else [],
        "columns": ["instruction", "dispatch", "issue", "finish"],
        "phases": json.loads(calendar),
        "axioms": check_axioms(facts, PROOFS),
    }
    return Seal(result, bodies)
