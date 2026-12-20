"""Bind the variable-length ASCII proof to a complete AArch64 function."""

import json
from dataclasses import dataclass
from pathlib import Path
from subprocess import run
from typing import Any

import sievebench as bench
from arm import PROBE_FLAGS
from clockwork import digest, executable, matches
from contract import rules
from fold import TARGET
from gate import BULK, ROOT, check_axioms, lean

MODEL = f"{TARGET}/sieve-v1"
PROOFS = (
    "Joint.Scoreboard.Run.placed",
    "Joint.Scoreboard.Run.stretch",
    "Joint.Scoreboard.debit",
    "Joint.Scoreboard.trail",
    "Joint.Scoreboard.cover",
    "Joint.Pays.accounted",
    "Joint.Rail.Valid.repeat",
    "Joint.Rail.Valid.batch",
    "Joint.Batch.cut",
    "V3.Conveyor.service",
    "V3.Conveyor.drain",
    "Sieve.threshold",
    "Sieve.machine",
    "Sieve.correct",
    "Sieve.executed",
    "Sieve.borrow",
    "Sieve.mandatory",
    "Sieve.accounted",
    "Sieve.lower",
    "Sieve.limit",
    "Sieve.Funding.funded",
    "Sieve.Calendar.checked",
    "Sieve.saturated",
    "Sieve.stream",
    "Sieve.optimal",
    "Sieve.valid",
    "Sieve.released",
    "Sieve.causal",
    "Sieve.contest",
    "Sieve.tenth",
    "Sieve.supplyAt",
    "Sieve.online",
    "Sieve.blackout",
    "Sieve.catchup",
    "Sieve.linked",
)


@dataclass(frozen=True, slots=True)
class Seal:
    result: dict[str, Any]
    code: bytes

    def report(self) -> None:
        print(f"{bench.SYMBOL} · {len(self.code)} bytes · AAPCS64 + SVE")
        print("Q = ceil(((p mod 16) + n) / 16) ≥ 176 · arbitrary alignment")
        print(
            "sieve-v1 · optimal worst-case interval Q/3 ticks · three calls per Q ticks"
        )
        print(
            "Mixed batch · ceil(sum Q / 3) + 3…47 ticks, one charge for the whole batch"
        )
        print("Rivals: all correct Sieve.Accounts paths; A64 projection assumed.")
        if self.result.get("external"):
            print("matched: " + bench.SYMBOL)


def certify(tmp: Path, path: Path | None = None) -> Seal:
    name = bench.SYMBOL
    exe = tmp / "Sieve"
    run(
        [
            *BULK,
            "clang",
            *PROBE_FLAGS,
            f"-Wl,-e,{name}",
            bench.LIB / "sieve.S",
            "-o",
            exe,
        ],
        check=True,
    )
    code = executable(exe).function(name)
    symbols = {name: {"size": len(code), "hex": code.hex(), "sha256": digest(code)}}
    external = matches(path, symbols, (name,)) if path is not None else []
    proof = [
        "import Accelerando.Results.Sieve.Receipt",
        "namespace Accelerando.Sieve",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 6400000",
        f"def {name} : List Nat := {list(code)}",
        f"theorem linked (q : Slice) : Frontier q {name} := by",
        f"  rw [show {name} = program by decide +kernel]",
        "  exact optimal q",
        *[f"#print axioms Accelerando.{key}" for key in PROOFS],
        "#eval IO.println receipt.compress",
        "end Accelerando.Sieve",
    ]
    source = tmp / "Sieve.lean"
    source.write_text("\n".join(proof) + "\n")
    *facts, templates = lean(source).splitlines()
    result = {
        "model": MODEL,
        "abi": "AAPCS64 / Linux + SVE",
        "scope": "function",
        "contract": "Accelerando.Sieve.contract",
        "rules": rules("ASCII function", "AAPCS64"),
        "contract_sha256": digest((ROOT / "semantics.md").read_bytes()),
        "competitors": "Accelerando.Sieve.Accounts",
        "optimality": "Accelerando.Sieve.linked",
        "workload": "Independent calls. Worst over contents at fixed length and base.",
        "interval": "Q/3 ticks per invocation; Q aligned 16-byte sectors",
        "batch": "ceil(sum Q / 3) + 3 to + 47 ticks on nonempty batches of ASCII",
        "queue": "Online release prefixes: at most 44 ticks behind clairvoyant; ≤1.1× response at Q ≥ 1309.",
        "assumptions": [
            "The A64 encodings implement the stated instruction effects, including inactive SVE lanes.",
            "Each competing implementation projects to charged operations and admits replay on its observed sectors.",
            "Hot code and data, 16-byte SVE, perfect path prediction. No caller price.",
        ],
        "symbols": symbols,
        "external": external,
        "columns": ["word", "dispatch", "issue", "finish"],
        "phases": json.loads(templates),
        "axioms": check_axioms(facts, PROOFS),
    }
    return Seal(result, code)
