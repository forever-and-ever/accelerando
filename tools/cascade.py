"""Link every wave schedule and replay the theorem against the resulting symbols."""

import json
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from subprocess import run
from typing import Any

from capstone import CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN, Cs

import wordbench as bench
from arm import PROBE_FLAGS
from callers import Body
from clockwork import digest, matches
from contract import rules
from fold import ANVIL, TARGET
from gate import BULK, EVIDENCE, ROOT, check_axioms, lean
from linked import Image

PROFILES = ("ports", "pairs", "open")
LENGTHS = range(1, 17)
DATA = EVIDENCE / "cascade"
NAMESPACE = TARGET + "/variety-v1"
IMPORT = "import Accelerando.Results.Fold.Atlas"
PROOFS = (
    *ANVIL,
    "Fold.free",
    "Fold.Emit.rivals",
    "Fold.Emit.earliest",
    "Cascade.plays",
    "Cascade.fastest",
    "Cascade.kraft",
    "Cascade.one",
    "Cascade.value_preserved",
    "Cone.Tree.kraft",
    "Cone.Tree.hidden",
    "Cone.Tree.audible",
    "Puncture.adaptive",
    "Cone.Account.variety",
    "Words.recovers",
    "V3.Scalar.threshold",
    "V3.Scalar.tariff_valid",
    "V3.Scalar.label_cost",
    "V3.Relay.prefix_eq",
    "Fold.raw",
    "Fold.Emit.pressure",
    "Fold.Emit.covers",
    "Fold.Emit.optimal",
    "Fold.Atlas.checked",
    "Fold.Atlas.linked",
)


def symbol(profile: str, op: str, n: int) -> str:
    return f"accelerando_{profile}_{op}{n}"


def cells() -> list[bench.Case]:
    return [
        bench.Case(op, n, offset, False, "accelerando_" + profile)
        for offset, op, n, profile in product(
            range(0, 64, 8), bench.OPS, LENGTHS, PROFILES
        )
    ]


def assembly(bodies: list[Body]) -> str:
    dis = Cs(CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN)
    lines = [".text"]
    for body in bodies:
        name = body.name
        lines.extend(
            [".p2align 6", f".global {name}", f".type {name},%function", f"{name}:"]
        )
        for _, _, insn, args in dis.disasm_lite(body.code, 0):
            if insn not in {"add", "eor", "ldr", "ldp", "ret"}:
                raise ValueError(f"{name}: unexpected opcode {insn}")
            lines.append(f"    {insn} {args}".rstrip())
        lines.append(f".size {name}, .-{name}")
    lines.append('.section .note.GNU-stack,"",%progbits')
    return "\n".join(lines) + "\n"


@dataclass(frozen=True, slots=True)
class Seal:
    result: dict[str, Any]
    bodies: dict[str, Body]

    def summary(self) -> dict[str, object]:
        return {
            k: {
                "sha256": digest(b.code),
                "ticks": self.result["cases"][k]["forecasts"],
                "schedule_sha256": digest(
                    json.dumps(
                        self.result["cases"][k]["schedule"], sort_keys=True
                    ).encode()
                ),
            }
            for k, b in self.bodies.items()
        }

    def replay(self) -> None:
        if self.summary() != json.loads((DATA / "forecast.json").read_text()):
            raise ValueError("reduction generator or schedule changed")

    def report(self) -> None:
        print(
            "Word sum and XOR · Linux AAPCS64 · oracle and causal minima in model ticks"
        )
        print(f"{'words':6s}", *(f"{n:2d}" for n in LENGTHS))
        for p in PROFILES:
            costs = [
                self.result["cases"][symbol(p, "sum", n)]["minimum"] for n in LENGTHS
            ]
            print(f"{p:6s}", *(f"{t:2d}" for t in costs))
        print(
            f"{len(self.bodies)} certificates, {len({v.code for v in self.bodies.values()})} distinct bodies"
        )
        print(
            "anvil-v2: executable rivals, parallel binary branches, 8 hints, no supplied ledger.\n"
            "variety-v1: conditional on A64 projection and path budget."
        )
        if "external" in self.result:
            print(f"matched {len(self.result['external'])} external symbols")

    def emit(self, dest: Path, name: str | None = None) -> None:
        bodies = list(self.bodies.values()) if name is None else [self.bodies[name]]
        source = assembly(bodies)
        with dest.open("x") as out:
            out.write(source)

    def worker(self, tmp: Path) -> Path:
        exe, design = build(tmp, self.bodies)
        if design != json.loads((DATA / "cohort.json").read_text()):
            raise ValueError("cascade caller or test design changed")
        return exe


def build(tmp: Path, bodies: dict[str, Body]) -> tuple[Path, dict[str, object]]:
    asm = tmp / "cascade.S"
    asm.write_text(assembly(list(bodies.values())))
    exe = tmp / "cascade-worker"
    suite = cells()
    bench.build(tmp, exe, bodies, cells=suite, source=asm)
    return exe, bench.identity(exe, bodies, cells=suite)


def extract(tmp: Path) -> tuple[dict[str, Body], dict[str, dict[str, Any]]]:
    f = tmp / "Waves.lean"
    f.write_text(
        f"{IMPORT}\nopen Accelerando.Fold.Atlas\n"
        "#eval IO.println (Lean.toJson (titles,certificate)).compress\n"
    )
    names, info = json.loads(lean(f))
    cases = {}
    bodies = {}
    keys = product(PROFILES, bench.OPS, LENGTHS)
    for name, row, (profile, op, n) in zip(names, info, keys, strict=True):
        plan = row["schedule"]
        if (
            name != symbol(profile, op, n)
            or (row["profile"], row["op"], row["words"]) != (profile, op, n)
            or not plan
            or plan["ticks"] != row["minimum"]
            or row["forecasts"][profile] != row["minimum"]
            or not all(row["forecasts"].get(k) for k in PROFILES)
        ):
            raise ValueError(f"missing or inconsistent cascade evidence for {name}")
        bodies[name] = Body(name, bytes(row.pop("code")))
        cases[name] = row
    return bodies, cases


def certify(tmp: Path, path: Path | None = None) -> Seal:
    bodies, cases = extract(tmp)
    asm = tmp / "Emitted.S"
    asm.write_text(assembly(list(bodies.values())))
    exe = tmp / "Emitted"
    run(
        [*BULK, "clang", *PROBE_FLAGS, "-Wl,-e,accelerando_ports_sum1", asm, "-o", exe],
        check=True,
    )
    image = Image.read(exe, machine=183)
    linked = {k: image.function(k) for k in bodies}
    if any(linked[k] != b.code for k, b in bodies.items()):
        raise ValueError("assembly did not round trip the generated bytes")
    proof = tmp / "Emitted.lean"
    proof.write_text(
        "\n".join(
            [
                IMPORT,
                "namespace Accelerando.Fold.Atlas",
                "set_option maxRecDepth 16384",
                "set_option maxHeartbeats 30000000",
                f"def actual : List (List Nat) := {[list(code) for code in linked.values()]}",
                "theorem linked : actual.length = 96 ∧ ∀ pair ∈ suite.zip actual, Certified pair.1 pair.2 :=",
                "  checked actual (by decide +kernel)",
                "end Accelerando.Fold.Atlas",
                *(f"#print axioms Accelerando.{p}" for p in PROOFS),
            ]
        )
        + "\n"
    )
    symbols = {
        name: {"size": len(code), "hex": code.hex(), "sha256": digest(code)}
        for name, code in linked.items()
    }
    result: dict[str, Any] = {
        "model": NAMESPACE,
        "policy": TARGET + "/relay-v1",
        "scope": "function",
        "abi": "AAPCS64 / Linux",
        "contract": "Accelerando.AArch64.Harvest.contract",
        "competitors": "Accelerando.Fold.competitors",
        "optimality": "Accelerando.Fold.Atlas.linked",
        "register_machine": {
            "model": TARGET + "/anvil-v2",
            "theorem": "Accelerando.Fold.Emit.rivals",
            "first_use": "Accelerando.Fold.Emit.earliest",
            "shared_front": TARGET + "/passage-v1",
            "rivals": "parallel branches, 2 outcomes, 8 hints; translated witness on the fixed entry family",
        },
        "rules": rules("Generated word folds", "AAPCS64"),
        "lengths": list(LENGTHS),
        "contract_sha256": digest((ROOT / "semantics.md").read_bytes()),
        "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "assumptions": [
            "The generated-word extension of the contract fixes N separately for every function, from 1 through 16.",
            "Faithful A64 projection to the chosen issue profile and timed cone law.",
            "The rival admits fewer path labels than required_labels under the variety law.",
            "Empty scoreboard and four new operations per tick. No misprediction or cache misses in the witness.",
        ],
        "reading": "The mass exceeds 2^(minimum-1). Each placement [start,route] indexes one graph job. The three forecasts use the same linked body.",
        "symbols": symbols,
        "cases": cases,
        "axioms": check_axioms(lean(proof).splitlines(), PROOFS),
    }
    if path is not None:
        result["external"] = matches(path, symbols, tuple(symbols))
    return Seal(result, bodies)
