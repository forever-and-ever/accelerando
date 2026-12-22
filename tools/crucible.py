"""Certify 96 widening programs and isolate the time price of store fission."""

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
from widen import LIB, PAIRS, Pair

MODEL = f"{TARGET}/crucible-v1"
SOURCE = LIB / "strip.S"
FORMS = ("p", "s")
TOURNAMENT = "-Wa,-defsym,TOURNAMENT=1"


@dataclass(frozen=True, slots=True)
class Strip:
    pair: Pair
    g: int

    @property
    def name(self) -> str:
        return f"{self.pair.tag}_{self.g}"

    def symbol(self, form: str) -> str:
        return f"strip_{form}{self.g}_{self.pair.tag}"

    def proof(self, bodies: dict[str, bytes]) -> list[str]:
        a, b = (self.symbol(f) for f in FORMS)
        arg = f"{self.pair.mode} {self.g}"
        return [
            f"def {a} : List Nat := {list(bodies[a])}",
            f"def {b} : List Nat := {list(bodies[b])}",
            f"theorem linked_{self.name} (r : Request) (m : r.slice.mode = {self.pair.mode})",
            f"    (g : r.g = {self.g}) : Duet r {a} {b} := by",
            f"  rw [show {a} = program {arg} by decide +kernel,",
            f"      show {b} = Split.code {arg} by decide +kernel,← m,← g]",
            "  exact duet r",
        ]


STRIPS = tuple(Strip(p, g) for p in PAIRS for g in range(1, 9))
SYMBOLS = tuple(k.symbol(f) for k in STRIPS for f in FORMS)
PROOFS = (
    "ISA.Cursor.Runs.unique",
    "ISA.Cursor.Runs.fetched",
    "AArch64.Extend.Fission.rewrite",
    "Bands.cover",
    "Bands.separates",
    "Bands.Fork.static",
    "Bands.Probe.streaming",
    "Inventory.Order.indistinguishable",
    "Inventory.Order.substitute",
    "Inventory.Order.frontier",
    "Inventory.Order.lower",
    "Inventory.Order.tight",
    "Inventory.Order.drift",
    "Inventory.Order.done",
    "Inventory.Order.maximal",
    "Inventory.Covers.join",
    "Inventory.Covers.cut",
    "Inventory.Cut.price",
    "Inventory.Cut.excess",
    "Inventory.Cut.rigid",
    "Joint.Refill.pulse",
    "Joint.Refill.interval",
    "Joint.Refill.restart",
    "Joint.Refill.response",
    "Joint.Metered.credit",
    "Joint.Lattice.retime",
    "Joint.Service.Stage.quench",
    "Joint.Scoreboard.Dwell.reclaim",
    "Slope.excludes",
    "Crucible.rich",
    "Crucible.machine",
    "Crucible.correct",
    "Crucible.Rhythm.stamps",
    "Crucible.Rhythm.checked",
    "Crucible.peak",
    "Crucible.online",
    "Crucible.catchup",
    "Crucible.excludes",
    "Crucible.occupancy",
    "Crucible.rigidity",
    "Crucible.tie",
    "Crucible.optimal",
    "Crucible.count",
    "Crucible.leanCount",
    "Crucible.splitCount",
    "Crucible.Split.correct",
    "Crucible.Split.compete",
    "Crucible.Split.sustained",
    "Crucible.race",
    "Crucible.duet",
    "Move.Safe.least",
    "Move.Funds.clear",
    "Move.excludes",
    "Move.splice",
    "Move.circuitMean",
    "Joint.Cadence.Balanced.spectrum",
    "Crucible.pairedColours",
    "Crucible.splitColours",
    "Paint.Packing.cut",
    "Paint.stride",
    "Store.Machine.Returns.receipt",
    "Streak.Envelope.margin",
    "Crucible.Hammer.issued",
    "Crucible.Hammer.effect",
    "Crucible.Hammer.tenth",
    "Crucible.Hammer.outlier",
    *(f"Crucible.linked_{k.name}" for k in STRIPS),
)


@dataclass(frozen=True, slots=True)
class Seal:
    result: dict[str, Any]
    bodies: dict[str, bytes]

    def report(self) -> None:
        print("Crucible · 12 conversions × 8 unrolls × 2 store forms · AAPCS64 + SVE")
        print("Q output sectors of 16 bytes · 32 ≤ Q < 65536 · g divides Q/8")
        print("crucible-v1 · independent calls · sustained worst-case ticks")
        print("Paired: Q(m+w)/r · all accounted rivals · 0 < r ≤ 2(m+w), 0 ≤ m ≤ w")
        print("3/6/1 at r=16: 9Q/16 paired vs 10Q/16 for ≥Q single charges")
        print("Same burst, same structural Q/2 · A64 projection assumed.")
        if self.result["external"]:
            print("matched: " + ", ".join(self.result["external"]))


def assemble(exe: Path) -> dict[str, bytes]:
    run(
        [
            *BULK,
            "clang",
            *PROBE_FLAGS,
            f"-Wl,-e,{SYMBOLS[0]}",
            TOURNAMENT,
            SOURCE,
            "-o",
            exe,
        ],
        check=True,
    )
    image = executable(exe)
    return {name: image.function(name) for name in SYMBOLS}


def certify(tmp: Path, path: Path | None = None) -> Seal:
    bodies = assemble(tmp / "Crucible")
    proof = [
        "import Accelerando.Results.Crucible.Receipt",
        "namespace Accelerando.Crucible",
        "set_option maxRecDepth 16384",
        "set_option maxHeartbeats 22000000",
    ]
    for k in STRIPS:
        proof.extend(k.proof(bodies))
    proof += [
        *(f"#print axioms Accelerando.{key}" for key in PROOFS),
        "#eval IO.println receipt.compress",
        "end Accelerando.Crucible",
    ]
    source = tmp / "Crucible.lean"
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
        "contract": "Accelerando.Widen.contract + Accelerando.Crucible.Fit",
        "rules": rules("Aligned widening function", "AAPCS64"),
        "contract_sha256": digest((ROOT / "semantics.md").read_bytes()),
        "competitors": "Accelerando.Crucible.Offer",
        "optimality": {
            k.symbol(f): f"Accelerando.Crucible.linked_{k.name}"
            for k in STRIPS
            for f in FORMS
        },
        "workload": "Backlogged independent calls. Worst input for a fixed legal shape.",
        "interval": "Paired: Q(m+w)/r for 0 < r ≤ 2(m+w), 0 ≤ m ≤ w. Q output sectors.",
        "nominal": {"mint": 3, "transfer": 6, "single": 1, "rate": 16, "burst": 17},
        "solo": "10Q/16 at nominal prices for the class with ≥Q single surcharges.",
        "queue": "Ordered arrivals. ≤10 openings behind, ≤110 in flight.",
        "assumptions": [
            "A64 encodings have the modeled effects. All rivals pay the inventory charge.",
            "Repeated independent inputs, 16-byte SVE, hot code and data, perfect prediction.",
            "Shared credits. Structural capacity, timing and tariff are model assumptions.",
        ],
        "symbols": symbols,
        "external": matches(path, symbols, SYMBOLS) if path is not None else [],
        "columns": ["dispatch", "issue", "finish", "mints", "writes", "paired"],
        "bars": json.loads(calendar),
        "axioms": check_axioms(facts, PROOFS),
    }
    return Seal(result, bodies)
