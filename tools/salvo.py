"""Bind the paced XOR curve to one Linux AArch64 symbol."""

import json
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from subprocess import run
from typing import Any

from arm import PROBE_FLAGS
from clockwork import digest, matches
from contract import rules
from gate import BULK, EVIDENCE, ROOT, check_axioms, lean
from linked import Image
from surface import NAMESPACE

NAME = "accelerando_xor4096"
SOURCE = ROOT / "kernels/bitset/xor4096.S"
DATA = EVIDENCE / "salvo"
PROOFS = (
    "Joint.Window.shared",
    "Joint.Pace.repeats",
    "Joint.Radix.checked",
    "Palette.fallback",
    "Palette.Cut.residue",
    "Palette.Residue.force",
    "Symmetric.volley",
    "V3.Response.value",
    "Salvo.decoded",
    "Salvo.charged",
    "Salvo.correct",
    "Salvo.accounted",
    "Salvo.invoice",
    "Salvo.balance",
    "Salvo.supported",
    "Salvo.mean",
    "Salvo.solo",
    "Salvo.timely",
    "Salvo.fastest",
    "Salvo.sacrifice",
)


@dataclass(frozen=True, slots=True)
class Seal:
    result: dict[str, Any]

    @property
    def minimum(self) -> Fraction:
        return min(Fraction(t, n) for _, t, n in self.curve())

    def curve(self) -> list[tuple[int, int, int]]:
        return [
            (p["deadline"], p["ticks"], p["calls"])
            for p in self.result["layouts"][0]["curve"]
        ]

    def summary(self) -> dict[str, Any]:
        return {
            "model": self.result["model"],
            "symbols": self.result["symbols"],
            "curve": [list(p) for p in self.curve()],
            "layouts_sha256": digest(
                json.dumps(self.result["layouts"], sort_keys=True).encode()
            ),
        }

    def replay(self) -> None:
        if self.summary() != json.loads((DATA / "forecast.json").read_text()):
            raise ValueError("xor4096 proof differs from evidence/salvo/forecast.json")

    def report(self) -> None:
        print(f"{NAMESPACE}  ports  AAPCS64  model cycles")
        print("D, A, B aligned to 16 bytes. A-D, B-D ≡ 0, 64 or 64, 0 mod 128.")
        first, *rest = self.curve()
        print(
            f"Isolated minimum: {first[0]}. Independent-call minimum: {self.minimum}."
        )
        for deadline, ticks, calls in rest:
            print(
                f"Minimum interval at response ≤ {deadline}: {Fraction(ticks, calls)}"
            )
        print(
            "Salvo.timely: all correct eligible behaviors; arbitrary A64 projection assumed"
        )
        print(
            "Minimum mean response at peak rate: 91/3. Mean response + 2 × interval ≥ 73."
        )
        print(NAME + ("  external match" if self.result.get("external") else ""))


def certify(tmp: Path, path: Path | None = None) -> Seal:
    ELF = tmp / "wide"
    run([*BULK, "clang", *PROBE_FLAGS, f"-Wl,-e,{NAME}", SOURCE, "-o", ELF], check=True)
    code = Image.read(ELF, machine=183).function(NAME)
    symbols = {NAME: {"size": len(code), "hex": code.hex(), "sha256": digest(code)}}
    proof = [
        "import Accelerando.Results.Salvo.Receipt",
        "open Accelerando Salvo",
        "set_option maxRecDepth 65536",
        "set_option maxHeartbeats 30000000",
        *[f"#print axioms Accelerando.{p}" for p in PROOFS],
        f"def linked : List Nat := {list(code)}",
        "theorem matchImage : linked = bytes := by decide +kernel",
        "example (s : Bool) : (clock s).clock.Optimal (contract s) (eligible s)",
        "    (V3.Slice.routine 512 linked) 28 := by rw [matchImage]; exact solo s",
        "example (s : Bool) : Joint.Fastest (clock s) (contract s) (eligible s)",
        "    (V3.Slice.routine 512 linked) 64 3 := by rw [matchImage]; exact fastest s",
    ]
    for order, point in (
        ("tight", "29,44,2"),
        ("tempo", "30,43,2"),
        ("flood", "31,64,3"),
    ):
        proof.extend(
            [
                "example (s : Bool) : Joint.Timely (clock s) (contract s) (eligible s)",
                f"    (V3.Slice.routine 512 linked) ⟨{point}⟩ := by",
                f"  rw [matchImage]; exact timely s .{order} (by decide)",
                "example (s : Bool) : Joint.Support (clock s) (contract s) (eligible s)",
                f"    (V3.Slice.routine 512 linked) ⟨{point}⟩ 2 1 73 := by",
                f"  rw [matchImage]; exact supported s .{order} (by decide)",
            ]
        )
    proof.append("#eval IO.println Receipt.certificate.compress")
    source = tmp / "Wide.lean"
    source.write_text("\n".join(proof) + "\n")
    *lines, output = lean(source).splitlines()
    result = {
        "model": NAMESPACE,
        "profile": "ports",
        "abi": "AAPCS64 / Linux",
        "scope": "function",
        "contract": "Accelerando.Salvo.contract",
        "competitors": "Accelerando.Salvo.eligible",
        "interval": "Accelerando.Salvo.fastest",
        "latency": "Accelerando.Salvo.solo",
        "response": "Accelerando.Salvo.timely",
        "price": "Accelerando.Salvo.supported",
        "rules": rules("Wide bitmap function", "AAPCS64"),
        "contract_sha256": digest((ROOT / "semantics.md").read_bytes()),
        "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "assumptions": [
            "The A64 leaf decoder and ordinary-memory projection are faithful.",
            "Rivals must replay on charged observations, including address effects and hidden work.",
            "Fresh independent calls at one relative phase; the clock chooses the best legal placements.",
        ],
        "axes": {
            "phase": "A and B start sectors relative to D, modulo eight.",
            "curve": "First point: isolated latency only. Rest: minimum ticks/calls with all completions by deadline.",
            "placements": "One [start, route] per job. Start is relative to origin; route indexes from zero.",
            "graph": "Packet jobs, then dispatch, then issue in normalized operation order. Pool all reservations modulo ticks.",
        },
        "symbols": symbols,
        "axioms": check_axioms(lines, PROOFS),
        **json.loads(output),
    }
    if path is not None:
        result["external"] = matches(path, symbols, (NAME,))
    return Seal(result)
