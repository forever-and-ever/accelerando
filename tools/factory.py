"""Emit one of 16! independently checkable A64 instruction streams per mask and size."""

from argparse import ArgumentTypeError
from dataclasses import dataclass
from math import factorial
from pathlib import Path
from subprocess import run

import dense
from arm import PROBE_FLAGS
from gate import BULK

COUNT = factorial(16)
COLUMNS = tuple(i // 4 + 4 * (i % 4) for i in range(16))
MNEMONIC = {"and": "and", "or": "orr", "xor": "eor", "andnot": "bic"}


def index(order: tuple[int, ...]) -> int:
    if sorted(order) != list(range(16)):
        raise ValueError("expected a permutation of 0 through 15")
    return sum(
        sum(x < y for x in order[:i]) * (COUNT // factorial(y + 1))
        for i, y in enumerate(order)
    )


def unpack(serial: int) -> tuple[int, ...]:
    if not 0 <= serial < COUNT:
        raise ValueError(f"expected an order number from 0 through {COUNT - 1}")
    digits = []
    for radix in range(16, 0, -1):
        serial, position = divmod(serial, radix)
        digits.append(position)
    tiles = []
    for tile, position in enumerate(reversed(digits)):
        tiles.insert(position, tile)
    return tuple(tiles)


def parse(value: str) -> int:
    try:
        if "," in value:
            return index(tuple(map(int, value.split(","))))
        serial = int(value)
        unpack(serial)
        return serial
    except ValueError as e:
        raise ArgumentTypeError(str(e)) from None


@dataclass(frozen=True, slots=True)
class Recipe:
    op: str
    size: int
    serial: int

    @property
    def symbol(self) -> str:
        return f"{dense.symbol(self.op, self.size)}_o{self.serial}"

    def source(self) -> str:
        order = unpack(self.serial)
        name = self.symbol
        combine = MNEMONIC[self.op]
        lines = [
            f"/* Linux AArch64. {self.size} bytes per span, aligned to 16.",
            "   X0: destination, identical to or disjoint from each input in X1 and X2. */",
            ".text",
            ".p2align 6",
            f".global {name}",
            f".type {name},%function",
            f"{name}:",
            f"    movz x3, #{self.size // 512}",
            "1:",
        ]
        for tile in order:
            displacement = f", #{32 * tile}" if tile else ""
            lines.extend(
                [
                    f"    ldp q0, q1, [x1{displacement}]",
                    f"    ldp q2, q3, [x2{displacement}]",
                    f"    {combine} v0.16b, v0.16b, v2.16b",
                    f"    {combine} v1.16b, v1.16b, v3.16b",
                    f"    stp q0, q1, [x0{displacement}]",
                ]
            )
        lines.extend(
            [
                "    add x1, x1, #512",
                "    add x2, x2, #512",
                "    add x0, x0, #512",
                "    subs x3, x3, #1",
                "    b.ne 1b",
                "    ret",
                f".size {name}, .-{name}",
                '.section .note.GNU-stack,"",%progbits',
            ]
        )
        return "\n".join(lines) + "\n"

    def certify(self, tmp: Path, exe: Path) -> dense.Seal:
        return dense.admit(
            tmp, exe, self.symbol, self.op, self.size, serial=self.serial
        )


def emit(tmp: Path, recipe: Recipe, output: Path) -> dense.Seal:
    code = recipe.source()
    asm = tmp / "Generated.S"
    asm.write_text(code)
    exe = tmp / "panel"
    run(
        [*BULK, "clang", *PROBE_FLAGS, f"-Wl,-e,{recipe.symbol}", asm, "-o", exe],
        check=True,
    )
    seal = recipe.certify(tmp, exe)
    with output.open("x") as f:
        f.write(code)
    return seal
