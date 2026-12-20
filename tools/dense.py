"""Bind a specialization of the dense mask theorem to linked AAPCS64 functions."""

import json
from dataclasses import dataclass
from fractions import Fraction
from math import factorial
from pathlib import Path
from subprocess import CalledProcessError, run
from typing import Any

from clockwork import digest, executable, matches
from contract import rules
from gate import BULK, EVIDENCE, ROOT, check_axioms, lean
from linked import Image

NAMESPACE = "accelerando/aarch64/neoverse-v3/weave-v1"
SOURCE = ROOT / "kernels/dense"
DATA = EVIDENCE / "dense"
SIZE = 8192
MAX_BYTES = 512 * 65535
OPS = {"and": "inter", "or": "union", "xor": "xor", "andnot": "diff"}
PROOFS = (
    "Joint.Loom.fill",
    "Joint.Loom.space",
    "Joint.Frame.train",
    "Experiment.Contacts.force",
    "ISA.Loop.simulate",
    "AArch64.Panel.movz",
    "AArch64.Panel.sound",
    "Dense.decoded",
    "Dense.sectors",
    "Dense.counted",
    "Dense.emitted",
    "Dense.correct",
    "Dense.admission",
    "Dense.bottleneck",
    "Dense.pooled",
    "Dense.sound",
    "Dense.bounded",
    "Dense.optimal",
    "Dense.isolated",
    "Joint.Frame.launch",
    "Dense.timely",
)


def symbol(op: str, size: int = SIZE) -> str:
    if op not in OPS or not 512 <= size <= MAX_BYTES or size % 512:
        raise ValueError("expected a mask operation and 512 times 1..65535 bytes")
    return f"accelerando_{op}_{size}"


def assemble(tmp: Path, size: int) -> Path:
    exe = tmp / f"mask-{size}"
    entry = symbol("xor", size)
    run(
        [
            *BULK,
            "clang",
            "--target=aarch64-linux-gnu",
            "-nostdlib",
            "-static",
            "-fuse-ld=lld",
            "-Wl,--build-id=none",
            f"-Wl,-e,{entry}",
            f"-DACCELERANDO_MASK_BYTES={size}",
            SOURCE / "mask.S",
            "-o",
            exe,
        ],
        check=True,
    )
    return exe


@dataclass(frozen=True, slots=True)
class Seal:
    result: dict[str, Any]

    @property
    def interval(self) -> Fraction:
        return Fraction(self.result["ticks"], self.result["calls"])

    def summary(self) -> dict[str, Any]:
        data = self.result
        return {
            k: data[k]
            for k in (
                "model",
                "bytes",
                "symbols",
                "latency_min",
                "latency_max",
                "ticks",
                "calls",
                "residence",
            )
        } | {
            "calendar_sha256": digest(
                json.dumps(data["calendar"], sort_keys=True).encode()
            )
        }

    def replay(self) -> None:
        if self.summary() != json.loads((DATA / "forecast.json").read_text()):
            raise ValueError(
                "mask schedule or symbols differ from evidence/dense/forecast.json"
            )

    def report(self) -> None:
        data = self.result
        print(f"{NAMESPACE}  AAPCS64  model cycles  {data['bytes']} bytes")
        print(f"Independent-call minimum: {self.interval} ({float(self.interval):.3f})")
        print(
            f"Isolated minimum lies in [{data['latency_min']}, {data['latency_max']}]"
        )
        print(
            f"Peak-rate response ≤ {data['response_max']}, residence ≤ {data['residence']}"
        )
        print(
            f"{data['interval']}: all correct Dense.admits behaviors; arbitrary A64 projection assumed"
        )
        for k in data["symbols"]:
            print(k + ("  external match" if k in data.get("external", ()) else ""))


def certify(tmp: Path, size: int = SIZE, path: Path | None = None) -> Seal:
    """Check literal code and the objective at the chosen size, not just a proof name."""
    image = Image.read(assemble(tmp, size), machine=183)
    n = size // 512
    symbols = {}
    proof = [
        "import Accelerando.Results.Dense.Receipt",
        "open Accelerando Dense AArch64.Block",
        "set_option maxRecDepth 8192",
    ]
    for op, logic in OPS.items():
        name = symbol(op, size)
        code = image.function(name)
        symbols[name] = {"size": len(code), "hex": code.hex(), "sha256": digest(code)}
        word = f"raw_{op}"
        proof.extend(
            [
                f"def {word} : List Nat := {list(code)}",
                f"theorem bound_{op} : {word} = image .{logic} {n} := by decide +kernel",
                (
                    f"example : Joint.Fastest (V3.Weave.model Dense.Id) (contract {size} (eval .{logic})) "
                    f"(admits .{logic} (n := {n}) (by decide)) (routine record {word}) {64 * n} 3 := by"
                ),
                f"  rw [bound_{op}]; exact optimal .{logic} (n := {n}) (by decide) (by decide)",
                f"example : Peak .{logic} {n} 0 (by decide) {word} := by",
                f"  rw [bound_{op}]; exact timely .{logic} (n := {n}) (by decide) (by decide)",
                (
                    f"example : (V3.Weave.model Dense.Id).clock.Sandwich (contract {size} (eval .{logic})) "
                    f"(admits .{logic} (n := {n}) (by decide)) (routine record {word}) {(64 * n + 2) // 3 + 3} {4 * ((16 * n - 1) // 3) + 33} := by"
                ),
                f"  rw [bound_{op}]; exact isolated .{logic} (n := {n}) (by decide) (by decide)",
            ]
        )
    proof.extend(
        [
            "example (φ : Phase) (m start : Nat) : (stream φ m).frame.Resides (marks φ start) 42 :=",
            "  residence φ m start",
            f"#eval IO.println (Receipt.certificate {n}).compress",
        ]
    )
    result = seal(tmp, symbols, proof, PROOFS, external=False)
    if path is not None:
        result["external"] = matches(path, symbols, tuple(symbols))
    return Seal(result)


def seal(
    tmp: Path,
    symbols: dict[str, Any],
    proof: list[str],
    axioms: tuple[str, ...],
    *,
    external: bool,
) -> dict[str, Any]:
    offset = proof.index("open Accelerando Dense AArch64.Block")
    proof[offset:offset] = [f"#print axioms Accelerando.{p}" for p in axioms]
    source = tmp / "Mask.lean"
    source.write_text("\n".join(proof) + "\n")
    *lines, output = lean(source).splitlines()
    result = {
        "model": NAMESPACE,
        "abi": "AAPCS64 / Linux",
        "scope": "function",
        "contract": "Accelerando.Dense.contract",
        "competitors": "Accelerando.Dense.admits",
        "interval": "Accelerando.Dense.specialize"
        if external
        else "Accelerando.Dense.optimal",
        "paced": "Accelerando.Dense.specialize"
        if external
        else "Accelerando.Dense.timely",
        "latency": "Accelerando.Dense.bracket"
        if external
        else "Accelerando.Dense.isolated",
        "residence": 58 if external else 42,
        "rules": rules("Dense function", "AAPCS64"),
        "contract_sha256": digest((ROOT / "semantics.md").read_bytes()),
        "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "assumptions": [
            "The decoder implements little-endian A64. Arbitrary rivals must project to the named stream and replay on observed input bytes.",
            "Steady state means independent calls on fresh data. V3 weave-v1 prices the best legal joint schedule, not a hardware policy.",
        ],
        "axes": {
            "ticks/calls": "minimum model cycles per invocation",
            "latency_min/max": "inclusive bracket on the minimum isolated completion time",
            "residence": "maximum ticks from dispatch through completion per occurrence on the winning train",
            "response_max": "maximum response per call on the same train, from the listed releases",
            "panel": "dispatch relative to floor(64 * panel / 3); omit inner setups and returns",
            "motif": "entry z mod 24, plus 16 * floor(z / 24) ticks; z is the virtual sector in semantics.md",
        },
        "symbols": symbols,
        "axioms": check_axioms(lines, axioms),
        **json.loads(output),
    }
    return result


def admit(
    tmp: Path, path: Path, name: str, op: str, size: int, *, serial: int | None = None
) -> Seal:
    """Certify an independently assembled panel. No whitelist of orders or encodings."""
    if op not in OPS or not 512 <= size <= MAX_BYTES or size % 512:
        raise ValueError("expected a mask operation and 512 times 1..65535 bytes")
    n = size // 512
    raw = executable(path).function(name)
    if len(raw) != 348:
        raise ValueError(f"{name}: expected a 348-byte loop, found {len(raw)}")
    symbols = {name: {"size": len(raw), "hex": raw.hex(), "sha256": digest(raw)}}
    logic = OPS[op]
    axioms = (
        "Joint.Ribbon.pack",
        "Joint.Frame.Sound.reorder",
        "Joint.Frame.transplant",
        "Joint.Frame.launch",
        "AArch64.Panel.sound",
        "Dense.correct",
        "Dense.admission",
        "Dense.Strip.periodic",
        "Dense.Strip.lifetime",
        "Dense.specialize",
        "Dense.bracket",
    )
    proof = [
        "import Accelerando.Results.Dense.Receipt",
        "open Accelerando Dense AArch64.Block",
        "set_option maxRecDepth 65536",
        "set_option maxHeartbeats 10000000",
        f"def binary : List Nat := {list(raw)}",
        f"theorem parsed : Recognizes .{logic} {n} binary (scan binary) := by decide +kernel",
        f"example : Peak .{logic} {n} 5 (by decide) binary :=",
        "  specialize parsed (by decide) (by decide)",
        f"example : (V3.Weave.model Dense.Id).clock.Sandwich (contract {size} (eval .{logic}))",
        f"    (admits .{logic} (n := {n}) (by decide)) (routine record binary)",
        f"    {(64 * n + 2) // 3 + 3} {(64 * n + 2) // 3 + 37} := bracket parsed (by decide) (by decide)",
        f"example (φ : Phase) (a : Nat) : (stream φ {n} (scan binary).order).frame.Resides",
        "    (Strip.placement (scan binary).order φ a) 58 := Strip.lifetime parsed.2.1 _ _ _",
        f"#eval IO.println (Receipt.linked {n} (scan binary)).compress",
    ]
    if serial is not None:
        if not 0 <= serial < factorial(16):
            raise ValueError("expected a tile order in range")
        axioms += (
            "Orders.distinct",
            "Dense.Tiles.accepts",
            "Dense.Tiles.family",
            "Dense.Tiles.injective",
        )
        proof.insert(0, "import Accelerando.Results.Dense.Factory")
        proof.insert(
            -1,
            f"example : binary = Tiles.indexed .{logic} {n} ⟨{serial},by decide⟩ := by decide +kernel",
        )
    try:
        result = seal(tmp, symbols, proof, axioms, external=True)
    except CalledProcessError as error:
        if "proved that the proposition" not in str(error.output):
            raise
        raise ValueError(
            f"{name}: could not certify {op} on {size} bytes; check the loop envelope and register dataflow"
        ) from None
    result.update(external=[name], operation=op)
    if serial is not None:
        result.update(order=serial, generator="Accelerando.Dense.Tiles.indexed")
    return Seal(result)
