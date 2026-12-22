"""Certify both branches, including the test and the actual return."""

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
from gate import BULK, ROOT, check_axioms, lean
from linked import Image

TARGET = "accelerando/aarch64/neoverse-v3"
ANVIL = (
    "Puncture.cylinder",
    "Spur.Expr.lock",
    "Spur.Program.converse",
    "AArch64.Anvil.correct",
    "V3.Anvil.tickets",
    "V3.Anvil.transport",
    "V3.Anvil.excludes",
    "Joint.Arbiter.released",
    "V3.Relay.pipeline",
    "V3.Anvil.first_use",
    "AArch64.Anvil.isolate",
    "AArch64.Anvil.compulsory",
    "V3.Anvil.excludes_passage",
    "Fold.soonest",
    "V3.Scalar.ban",
    "Fold.Translate.attained",
)
PROOFS = (
    *ANVIL,
    "Fold.free",
    "Fold.both",
    "Fold.handoff",
    "Puncture.bound",
    "Puncture.adaptive",
    "Cone.Tree.kraft",
    "Cone.Tree.hidden",
    "Cone.Account.variety",
    "V3.Scalar.label_cost",
    "Fold.robust",
    "Fuse.recovers",
    "Words.recovers",
    "Cone.Tree.price",
    "Cone.Roots.eleven",
    "Cone.Account.bound",
    "V3.Scalar.excludes",
    "Joint.Arbiter.audited_refines",
    "V3.Relay.prefix_eq",
    "AArch64.Harvest.evaluate_body",
    "Fold.fixed",
    "Fold.verified",
    "Fold.aligned_pair",
    "Fold.causal",
    "Fold.optimal",
)
CASES = tuple((op, n) for op in bench.OPS for n in bench.SIZES)


@dataclass(frozen=True, slots=True)
class Seal:
    result: dict[str, Any]
    bodies: dict[str, Body]

    def predictions(self) -> dict[str, dict[str, int]]:
        return {
            f"{r['op']}{r['count']}": {
                k: r[k]["ticks"] for k in ("even", "odd", "pair", "split", "scalar")
            }
            for r in self.result["folds"]
        }

    def summary(self) -> dict[str, Any]:
        return {
            "predicted": self.predictions(),
            "schedule_sha256": digest(
                json.dumps(self.result["folds"], sort_keys=True).encode()
            ),
            "symbols": self.result["symbols"],
        }

    def replay(self) -> None:
        if self.summary() != json.loads((bench.DATA / "forecast.json").read_text()):
            raise ValueError("word reduction certificate changed")

    def report(self) -> None:
        print("AAPCS64 · sum mod 2^64 and XOR of N words · X0 in and out")
        print(
            "cone-v1: all accounted behaviors. relay-v1: four instructions/tick, oldest ready."
        )
        for name, row in self.predictions().items():
            size = self.result["symbols"][f"accelerando_{name}"]["size"]
            print(
                f"{name:6s}  {size:3d} bytes   {row['even']:2d} ticks  oracle and causal minimum"
            )
        if "external" in self.result:
            print("matched: " + ", ".join(self.result["external"]))
        print("Conditional on A64 projection. See semantics.md, Word fold.")


def certify(tmp: Path, path: Path | None = None) -> Seal:
    exe = tmp / "fold"
    run(
        [
            *BULK,
            "clang",
            *PROBE_FLAGS,
            "-Wl,-e,accelerando_sum8",
            bench.SOURCE,
            bench.LAB / "pairs.S",
            "-o",
            exe,
        ],
        check=True,
    )
    image = Image.read(exe, machine=183)
    symbols = {}
    bodies = bench.controls()
    facts = list(PROOFS)
    proof = [
        "import Accelerando.Results.Fold.Receipt",
        "import Accelerando.Results.Fold.Flight",
        "namespace Accelerando.Fold.Linked",
        "open AArch64.Harvest",
        "set_option maxRecDepth 16384",
        "set_option maxHeartbeats 30000000",
    ]
    outputs = []
    for op, n in CASES:
        key = f"{op}{n}"
        name = f"accelerando_{key}"
        code = image.function(name)
        pair = image.function(f"pair_{key}")
        bodies[name] = Body(name, code)
        bodies[f"pair_{key}"] = Body(f"pair_{key}", pair)
        bodies[f"split_{key}"] = Body(f"split_{key}", code[4 : 4 + 7 * n])
        symbols[name] = {"size": len(code), "hex": code.hex(), "sha256": digest(code)}
        size = f"z{n}"
        if op == "sum":
            proof.append(f"def {size} : Size := ⟨{n // 4},by decide,by decide⟩")
        proof.extend(
            [
                f"def b{key} : List Nat := {list(code)}",
                f"theorem h{key} : accepts {size} .{op} b{key} := by decide +kernel",
                f"theorem {key} : Clock.Duel V3.Scalar.model V3.Relay.clock",
                f"    (contract {n} .{op}) (eligible .{op} {n} (by decide))",
                f"    (run {size} b{key}) {n // 4 + 6} :=",
                f"  causal h{key}",
            ]
        )
        proof.extend(
            [
                f"theorem {key}_wide (p : V3.Issue) : Clock.Duel (V3.Scalar.clock p) V3.Relay.clock",
                f"    (contract {n} .{op}) (competitors {n} .{op} (by decide) {n // 4 + 5})",
                f"    (run {size} b{key}) {n // 4 + 6} :=",
                f"  robust (z := {size}) (op := .{op}) (bytes := b{key}) h{key} p",
                f"theorem {key}_free (p : V3.Issue) (odd : Bool) : Free p {n} .{op} true",
                f"    (arm {size} b{key} (pc {size} odd)) ({n // 4 + 5}) :=",
                f"  both (z := {size}) (op := .{op}) (bytes := b{key}) h{key} p odd",
                f"theorem {key}_first (p : V3.Issue) (odd : Bool) : Soonest p {n} .{op} true",
                f"    (arm {size} b{key} (pc {size} odd)) ({n // 4 + 6}) :=",
                f"  handoff (z := {size}) (op := .{op}) (bytes := b{key}) h{key} p odd",
            ]
        )
        facts.extend(
            (
                f"Fold.Linked.{key}",
                f"Fold.Linked.{key}_wide",
                f"Fold.Linked.{key}_free",
                f"Fold.Linked.{key}_first",
            )
        )
        scalar = bodies[f"scalar_{key}"].code
        outputs.append(f"Receipt.line {size} .{op} b{key} {list(pair)} {list(scalar)}")
    proof.extend(f"#print axioms Accelerando.{p}" for p in facts)
    proof.append("#eval IO.println (Lean.toJson [" + ", ".join(outputs) + "]).compress")
    proof.append("end Accelerando.Fold.Linked")
    source = tmp / "LinkedWords.lean"
    source.write_text("\n".join(proof) + "\n")
    *lines, output = lean(source).splitlines()
    folds = json.loads(output)
    for row, (op, n) in zip(folds, CASES, strict=True):
        if (
            row["op"] != op
            or row["count"] != n
            or any(
                not row[k] or row[k]["ticks"] != row["minimum"] for k in ("even", "odd")
            )
        ):
            raise ValueError(f"missing or inconsistent schedule for {op}{n}")
        for control in ("pair", "split", "scalar"):
            if not row[control]:
                raise ValueError(f"{control} {op}{n}: unsupported comparison")
    result = {
        "model": TARGET + "/cone-v1",
        "policy": TARGET + "/relay-v1",
        "abi": "AAPCS64 / Linux",
        "scope": "function",
        "register_machine": {
            "model": TARGET + "/anvil-v2",
            "theorem": "Accelerando.Fold.both",
            "first_use": "Accelerando.Fold.handoff",
            "shared_front": TARGET + "/passage-v1",
            "rivals": "parallel branches, 2 outcomes, 8 hints; both arms on the fixed entry family",
        },
        "alternative": {
            "model": TARGET + "/variety-v1",
            "profiles": ["ports", "pairs", "open"],
            "competitors": "Accelerando.Fold.competitors",
            "optimality": "Accelerando.Fold.robust",
            "condition": "Path labels identify the steering footprint; agreeing there fixes the answer wiring and charged rows. See the variety law.",
            "max_labels": {str(n): (256**8 - 1) // 8 ** (n - 2) for n in bench.SIZES},
        },
        "contract": "Accelerando.AArch64.Harvest.contract",
        "competitors": "Accelerando.Fold.eligible",
        "optimality": "Accelerando.Fold.causal",
        "rules": rules("Word fold", "AAPCS64"),
        "contract_sha256": digest((ROOT / "semantics.md").read_bytes()),
        "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "assumptions": [
            "Ordinary memory and faithful A64 projection, including the leading TBNZ.",
            "All information reaching X0 admits the timed cone ledger, including flag and address effects.",
            "Four GPR load results per tick, three-bit auxiliary inputs, serial material choices.",
            "An empty scoreboard and a ready base including the selection bit at tick zero.",
        ],
        "reading": "Placements [start,route] list dispatch jobs first, then execution jobs. Both arms include the test and return.",
        "symbols": symbols,
        "axioms": check_axioms(lines, tuple(facts)),
        "folds": folds,
    }
    if path is not None:
        result["external"] = matches(path, symbols, tuple(symbols))
    return Seal(result, bodies)
