"""Bind Lathe and a compiler rival to the same time model and ABI."""

import json
from dataclasses import dataclass
from pathlib import Path
from subprocess import run
from typing import Any

from clockwork import digest, executable, matches
from contract import rules
from gate import BULK, EVIDENCE, ROOT, TARGET, check_axioms, lean
from widen import LIB, PAIRS, Pair

MODEL = f"{TARGET}/lathe-v1"
SOURCE = LIB / "lathe.S"
DATA = EVIDENCE / "lathe"
SYMBOLS = tuple(f"lathe_{p.tag}" for p in PAIRS)
CONTROLS = tuple(f"{p.tag}_znhard" for p in PAIRS)
PROOFS = (
    "X86.SysV.resumed",
    "Joint.Scoreboard.Grant.thenDo",
    "Joint.Voucher.borrow",
    "Joint.Service.Stage.Valid.follows",
    "Joint.Service.Stage.prefixPlan",
    "Joint.Service.stagger",
    "Joint.Feed.predicts",
    "Embargo.frontier",
    "Embargo.Wheel.odds",
    "Embargo.Wheel.spoil",
    "Widen.Columns.changed",
    "Widen.Columns.recover",
    "Lathe.parsed",
    "Lathe.correct",
    "Lathe.optimal",
    "Lathe.interval",
    "Lathe.continuation",
    "Lathe.simultaneous",
    "Lathe.exclusion",
    "Lathe.enters",
    "Lathe.price",
    "Lathe.Request.risk",
    "Lathe.Request.one",
    "Lathe.Clang.parsed",
    "Lathe.Clang.equivalent",
    "Lathe.Clang.correct",
    "Lathe.Clang.nonempty",
    "Lathe.Clang.attainable",
    "Lathe.Clang.minimum",
    "Lathe.Clang.Isolate.attainable",
    "Lathe.Clang.edge",
    *(f"Lathe.linked_{p.tag}" for p in PAIRS),
    *(f"Lathe.race_{p.tag}" for p in PAIRS),
)


@dataclass(frozen=True, slots=True)
class Seal:
    result: dict[str, Any]
    bodies: dict[str, bytes]

    def report(self) -> None:
        print("Lathe · System V AMD64 + AVX2 · Zen 2 · 12 conversions")
        print("Q aligned output sectors of 32 bytes · Q ≥ 16, multiple of four")
        print("Steady interval Q · single call Q + 5 under the early advice limit")
        print("8 KiB · interval | dynamic instructions")
        print("Lathe   256   | 770")
        print("Clang   256½  | 708   (256 without indexed port sharing)")
        if self.result["external"]:
            print("matched: " + ", ".join(self.result["external"]))


def lines(p: Pair, bodies: dict[str, bytes]) -> list[str]:
    ours = f"lathe_{p.tag}"
    rival = f"{p.tag}_znhard"
    return [
        f"def {ours} : List Nat := {list(bodies[ours])}",
        f"def compiler_{p.tag} : List Nat := {list(bodies[rival])}",
        f"theorem linked_{p.tag} (r : Request) (m : r.slice.mode = {p.mode}) :",
        f"    Certificate r {ours} := by",
        f"  rw [show {ours} = program {p.mode} by decide +kernel,← m]",
        "  exact optimal r",
        f"theorem race_{p.tag} (r : Request) (m : r.slice.mode = {p.mode}) (n : r.t = 64) :",
        f"    Clang.Edge r {ours} compiler_{p.tag} := by",
        f"  rw [show {ours} = program {p.mode} by decide +kernel,",
        f"      show compiler_{p.tag} = Clang.code {p.mode} by decide +kernel,← m]",
        "  exact Clang.edge r n",
    ]


def assemble(tmp: Path) -> dict[str, bytes]:
    elf = tmp / "Lathe"
    run(
        [*BULK, "clang", "-nostdlib", f"-Wl,-e,{SYMBOLS[0]}", SOURCE, "-o", elf],
        check=True,
    )
    image = executable(elf, machine=62)
    captures = json.loads((DATA / "clang.json").read_bytes())
    return {name: image.function(name) for name in SYMBOLS} | {
        key: bytes.fromhex(captures[key]) for key in CONTROLS
    }


def certify(tmp: Path, path: Path | None = None) -> Seal:
    bodies = assemble(tmp)
    source = tmp / "Lathe.lean"
    proof = [
        "import Accelerando.Results.Lathe.Report",
        "namespace Accelerando.Lathe",
        *(line for p in PAIRS for line in lines(p, bodies)),
        *(f"#print axioms Accelerando.{key}" for key in PROOFS),
        "#eval IO.println receipt.compress",
        "end Accelerando.Lathe",
    ]
    source.write_text("\n".join(proof) + "\n")
    *facts, calendar = lean(source).splitlines()
    symbols = {
        name: {"hex": code.hex(), "size": len(code), "sha256": digest(code)}
        for name, code in bodies.items()
    }
    result = {
        "model": MODEL,
        "abi": "Linux / System V AMD64 + AVX2",
        "scope": "function",
        "contract": "Accelerando.Lathe.contract + Accelerando.Lathe.Fit",
        "rules": rules("AVX2 widening function", "System V AMD64"),
        "contract_sha256": digest((ROOT / "semantics.md").read_bytes()),
        "competitors": "Accelerando.Lathe.Request.Covers (rate); Lathe.Due (deadlines)",
        "workload": "Independent calls. Fresh inputs for response time.",
        "interval": "Q ticks per call for Q aligned 32-byte destination sectors.",
        "prefix": "F₀=0, Fᵢ=max(Fᵢ₋₁,releaseᵢ)+Qᵢ; deadline Fᵢ+5.",
        "optimality": {
            name: f"Accelerando.Lathe.linked_{p.tag}"
            for name, p in zip(SYMBOLS, PAIRS, strict=True)
        },
        "rivals": {
            name: f"Accelerando.Lathe.race_{p.tag}"
            for name, p in zip(CONTROLS, PAIRS, strict=True)
        },
        "assumptions": [
            "AVX2 effects, hot aligned data and code, one store sector per tick.",
            "The fixed Clang rivals use 8192 output bytes. Indexed stores occupy a load-capable port.",
            "Deadlines only: before tick 5 at most five assembled guesses with fewer than N transcripts, N=256^(32*source/destination width).",
        ],
        "symbols": symbols,
        "external": matches(path, symbols, tuple(symbols), machine=62)
        if path is not None
        else [],
        "columns": ["dispatch", "issue", "finish", "load ports", "stores"],
        "rows": "Lathe: middle, last. Clang: middle, first, last, only. Four ticks per turn.",
        "bars": json.loads(calendar),
        "axioms": check_axioms(facts, PROOFS),
    }
    return Seal(result, bodies)
