"""Check a nonempty implementation frontier against linked symbol bytes."""

import json
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
from typing import Any

import bitmap
from contract import rules
from gate import EVIDENCE, ROOT, check_axioms, lean
from linked import Image

DATA = EVIDENCE / "schedule"
NAMESPACE = "accelerando/aarch64/neoverse-v3/issue-v1"
PROOFS = (
    "Joint.Examples.fanout",
    "Joint.Examples.integral",
    "Joint.Examples.recurrence",
    "Joint.Refutation.excludes",
    "Joint.Controller.causal",
    "Joint.Controller.refinement",
    "Admission.compulsory",
    "Recency.bounded",
    "Recency.hit",
    "Recency.stationary",
    "Recency.repeated",
    "Joint.Scenario.implementable",
    "Joint.Scenario.finite",
    "Joint.Prophecy.offline",
    "Joint.Prophecy.blind",
    "Joint.Prophecy.online",
    "Joint.Repeats.tile",
    "Joint.interval",
    "Palette.Cut.required",
    "Palette.Cut.spill",
    "Bitset.Kernel.correct",
    "Bitset.Kernel.admitted",
    "Bitset.certified",
    "Bitset.between",
    "Bitset.minimum",
    "Bitset.forecast.fits",
    "Bitset.forecast.floor",
    "Bitset.Witness.ordered",
    "Bitset.Receipt.checked",
    "Bitset.Loop.exactRate",
    "Bitset.Loop.minimum",
    "Bitset.Measured.disjoint",
    "Bitset.Measured.exact",
)


def digest(code: bytes) -> str:
    return sha256(code).hexdigest()


@dataclass(frozen=True, slots=True)
class Seal:
    result: dict[str, Any]
    cases: list[bitmap.Case]

    def summary(self) -> dict[str, Any]:
        short = {}
        for name, profile in self.result["profiles"].items():
            short[name] = {
                "frontier": profile["frontier"],
                "forecasts": {
                    k: {
                        "latency": f["latency"],
                        "ticks": f["ticks"],
                        "calls": f["calls"],
                        "loop_ticks": f["loop"]["ticks"],
                    }
                    for k, f in profile["forecasts"].items()
                },
            }
        return {
            "model": self.result["model"],
            "symbols": self.result["symbols"],
            "profiles": short,
            "schedules_sha256": digest(
                json.dumps(self.result["profiles"], sort_keys=True).encode()
            ),
        }

    def replay(self) -> None:
        if self.summary() != json.loads((DATA / "forecast.json").read_text()):
            raise ValueError(
                "linked schedules differ from evidence/schedule/forecast.json"
            )

    def report(self) -> None:
        print(f"{NAMESPACE}  AAPCS64  joint schedules  (model cycles)")
        print(
            "Isolated latency, independent interval; different schedules of one function"
        )
        for name, profile in self.result["profiles"].items():
            for k in profile["frontier"]:
                f = profile["forecasts"][k]
                rate = f["ticks"] / f["calls"]
                print(f"{name:8} xor256_{k:6}  {f['latency']:2}  {rate:g}")
        print("Accelerando.Bitset.certified: all correct Bitset.admits behaviors")
        print("Projection of arbitrary A64 competitors assumed; see semantics.md")
        for k in self.result.get("external", ()):
            print(f"external match: {k}")


def link(tmp: Path, exe: Path) -> dict[str, Any]:
    image = Image.read(exe, machine=183)
    proof = [
        "import Accelerando",
        "open Accelerando Bitset",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 2500000",
        *[f"#print axioms Accelerando.{name}" for name in PROOFS],
    ]
    symbols = {}
    for k in bitmap.KERNELS:
        symbol = f"xor256_{k}"
        code = image.function(symbol)
        symbols[symbol] = {"size": len(code), "sha256": digest(code), "hex": code.hex()}
        proof.append(f"example : Kernel.bytes .{k} = {list(code)} := by decide +kernel")
        for layout in bitmap.LAYOUTS:
            label = f"{layout}_{k}"
            loop = image.function(label)
            symbols[label] = {"size": len(loop), "sha256": digest(loop)}
            proof.append(
                f"example : Measured.graph .{k} .{layout} {list(loop)} = some (Loop.four .{k})"
                " := Measured.exact (by decide +kernel)"
            )
    proof.append("#eval IO.println Receipt.report.compress")
    source = tmp / "Bind.lean"
    source.write_text("\n".join(proof) + "\n")
    *facts, output = lean(source).splitlines()
    return {
        "model": NAMESPACE,
        "abi": "AAPCS64 / Linux",
        "scope": "function",
        "contract": "Accelerando.Bitset.contract",
        "competitors": "Accelerando.Bitset.admits",
        "theorem": "Accelerando.Bitset.certified",
        "rules": rules("Bitmap function", "AAPCS64"),
        "contract_sha256": digest((ROOT / "semantics.md").read_bytes()),
        "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "assumptions": [
            "The A64 leaf projection implements the decoded register, memory and return effects.",
            "Each claimed rival projects to a locally accounted path, including control, addresses and hidden work.",
            "Timing is the best legal schedule under the selected issue rules.",
        ],
        "symbols": symbols,
        "axioms": check_axioms(facts, PROOFS),
        **json.loads(output),
    }


def executable(path: Path, *, machine: int = 183) -> Image:
    image = Image.read(path, machine=machine)
    with path.open("rb") as elf:
        header = elf.read(18)
    if int.from_bytes(header[16:18], "little") not in (2, 3):
        raise ValueError("provide a linked executable or shared object")
    return image


def matches(
    path: Path, symbols: dict[str, Any], names: tuple[str, ...], *, machine: int = 183
) -> list[str]:
    image = executable(path, machine=machine)
    found = []
    for name in names:
        if name in image.symbols:
            if image.function(name).hex() != symbols[name]["hex"]:
                raise ValueError(f"{path}: {name} differs from the certified body")
            found.append(name)
    if not found:
        raise ValueError(f"{path}: expected a sized symbol from {', '.join(names)}")
    return found


def certify(tmp: Path, path: Path | None = None) -> Seal:
    exe = tmp / "worker"
    batch = bitmap.worker(exe)
    result = link(tmp, exe)
    if path is not None:
        result["external"] = matches(
            path, result["symbols"], tuple(f"xor256_{k}" for k in bitmap.KERNELS)
        )
    return Seal(result, batch)
