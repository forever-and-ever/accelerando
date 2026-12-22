"""Differential census of all whole-instruction transpositions in the 8 KiB XOR panel."""

import json
import re
from itertools import combinations
from pathlib import Path

from capstone import CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN, Cs

import dense
from gate import lean

type Step = tuple[str, int, int, int, int]


def disassemble(code: bytes) -> list[Step]:
    result = []
    for _, _, mnemonic, args in Cs(CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN).disasm_lite(
        code, 0
    ):
        if mnemonic in ("ldp", "stp"):
            m = re.fullmatch(
                r"q(\d+), q(\d+), \[x([012])(?:, #(0x[\da-f]+|\d+))?\]", args
            )
            if not m:
                raise ValueError(f"unexpected memory operands: {args}")
            x, y, b = map(int, m.group(1, 2, 3))
            off = int(m[4] or "0", 0)
            if (b == 0) != (mnemonic == "stp") or off % 32 or off >= 512:
                raise ValueError(f"unexpected panel address: {args}")
            result.append((mnemonic, x, y, b, off // 16))
        elif mnemonic == "eor":
            m = re.fullmatch(r"v(\d+)\.16b, v(\d+)\.16b, v(\d+)\.16b", args)
            if not m:
                raise ValueError(f"unexpected SIMD operands: {args}")
            x, y, z = map(int, m.groups())
            result.append((mnemonic, x, y, z, 0))
        else:
            raise ValueError(f"unexpected instruction: {mnemonic} {args}")
    if len(result) != 80:
        raise ValueError("incomplete transposition panel")
    return result


def agrees(steps: list[Step], alias: int) -> bool:
    """An independent bit per incoming sector and register. All 128 bits follow the same path."""

    def basis(i: int) -> list[int]:
        return [1 << (32 * i + j) for j in range(32)]

    regs = basis(3)
    out = basis(0)
    spans = [out, out if alias & 1 else basis(1), out if alias & 2 else basis(2)]
    expected = [a ^ b for a, b in zip(spans[1], spans[2], strict=True)]
    for op, x, y, z, i in steps:
        if op == "ldp":
            regs[x], regs[y] = spans[z][i : i + 2]
        elif op == "stp":
            out[i], out[i + 1] = regs[x], regs[y]
        else:
            regs[x] = regs[y] ^ regs[z]
    return out == expected


def run(tmp: Path, seal: dense.Seal) -> dict[str, int]:
    code = bytes.fromhex(seal.result["symbols"][dense.symbol("xor")]["hex"])
    steps = disassemble(code[4:-24])
    trial = tmp / "Census.lean"
    trial.write_text(
        "import Accelerando.Results.Dense.Image\n"
        "open Accelerando Dense\n"
        f"def bytes : List Nat := {list(code)}\n"
        """
def swap (i j : Nat) :=
  let a := 4+i*4
  let b := 4+j*4
  let get := fun k => (bytes.drop k).take 4
  bytes.take a ++ get b ++ ((bytes.drop (a+4)).take (b-a-4)) ++ get a ++ bytes.drop (b+4)

def screen (i j : Nat) : Nat :=
  let code := swap i j
  if Recognizes .xor 16 code (scan code) then 1 else 0

#eval ((List.range 80).flatMap fun i => ((List.range 80).drop (i+1)).map (screen i))
"""
    )
    verdicts = json.loads(lean(trial))
    valid = accepted = identical = 0
    for (i, j), hit in zip(combinations(range(80), 2), verdicts, strict=True):
        steps[i], steps[j] = steps[j], steps[i]
        ok = all(agrees(steps, a) for a in range(4))
        steps[i], steps[j] = steps[j], steps[i]
        if hit and not ok:
            raise ValueError(f"panel checker admitted incorrect swap {i}, {j}")
        identical += steps[i] == steps[j]
        valid += ok
        accepted += hit
    return {
        "total": len(verdicts),
        "valid": valid,
        "accepted": accepted,
        "identical": identical,
    }
