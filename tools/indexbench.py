"""Freeze the Zen 2 address experiment and the exact compiler controls."""

import json
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from subprocess import run
from typing import Any

import lathe
from clockwork import digest, executable
from gate import BULK, ROOT
from widen import PAIRS, Pair

HERE = ROOT / "calibration/lathe"
SOURCES = (HERE / "panel.c", HERE / "repeat.S", lathe.SOURCE)
LOCK = lathe.DATA / "freeze.json"
STOCK = ("gendyn", "genhard", "zndyn", "znhard")


def baseline(pair: Pair, role: str) -> str:
    target = "arch=znver2" if role.startswith("zn") else "sse2"
    fixed = role.endswith("hard")
    output = "__builtin_assume_aligned(q, 32)" if fixed else "q"
    size = str(65536 // pair.dest) if fixed else "n"
    tag = "" if pair.signed else "u"
    return f"""
__attribute__((target("{target}"))) void {pair.tag}_{role}(
    const void *restrict p, unsigned long n, void *restrict q) {{
    const {tag}int{pair.source}_t *s = p;
    {tag}int{pair.dest}_t *t = {output};
    for (unsigned long i = 0; i < {size}; i++)
        t[i] = s[i];
}}
"""


@dataclass(frozen=True, slots=True)
class Arm:
    pair: Pair
    j: int
    indexed: bool

    @property
    def symbol(self) -> str:
        suffix = "scale" if self.indexed else "direct"
        return f"{self.pair.tag}_{suffix}{self.j}"

    def predicted(self) -> Fraction:
        return Fraction(256 + (32 * self.j if self.indexed else 0))

    def body(self) -> str:
        width = {8: "b", 16: "w", 32: "d", 64: "q"}
        p = self.pair
        n = 32 * p.source // p.dest
        op = f"vpmov{'s' if p.signed else 'z'}x{width[p.source]}{width[p.dest]}"
        index = ",%rsi" if self.indexed else ""
        name = self.symbol
        return "\n".join(
            [
                ".p2align 6",
                f".globl {name}",
                f".type {name},@function",
                f"{name}:",
                "mov %rsi,%rcx",
                "sub %rsi,%rdx" if self.indexed else "mov %rsi,%rax",
                "1:",
                *(f"{op} {n * k}(%rdi),%ymm{k}" for k in range(4)),
                *(f"movl {4 * k}(%rdi),%eax" for k in range(self.j)),
                *(f"vmovdqa %ymm{k},{32 * k}(%rdx{index})" for k in range(4)),
                f"add ${4 * n},%rdi",
                "add $128,%rdx",
                f"sub ${1024 // p.dest},%rcx",
                "jnz 1b",
                "vzeroupper",
                "ret",
                f".size {name},.-{name}",
            ]
        )


ARMS = tuple(Arm(p, j, x) for p in PAIRS for j in range(5) for x in (False, True))


def cells() -> dict[str, Pair]:
    return (
        {f"lathe_{p.tag}": p for p in PAIRS}
        | {f"{p.tag}_{role}": p for p in PAIRS for role in STOCK}
        | {x.symbol: x.pair for x in ARMS}
    )


def inputs() -> dict[str, str]:
    return {
        "cells.h": "".join(
            f"X({k},{p.source // 8},{p.dest // 8},{int(p.signed)})\n"
            for k, p in cells().items()
        ),
        "stock.c": "#include <stdint.h>\n"
        + "".join(baseline(p, role) for p in PAIRS for role in STOCK),
        "contest.S": ".text\n"
        + "\n".join(x.body() for x in ARMS)
        + '\n.section .note.GNU-stack,"",@progbits\n',
    }


def build(tmp: Path, target: Path) -> dict[str, str]:
    for name, text in inputs().items():
        (tmp / name).write_text(text)
    run(
        [
            *BULK,
            "clang",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wno-unused-parameter",
            "-I",
            tmp,
            tmp / "stock.c",
            tmp / "contest.S",
            *SOURCES,
            "-o",
            target,
        ],
        check=True,
    )
    image = executable(target, machine=62)
    return {key: digest(image.function(key)) for key in (*cells(), "seq")}


def freeze(symbols: dict[str, str], worker: str) -> dict[str, Any]:
    return {
        "inputs": {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in SOURCES},
        "generated": {name: digest(text.encode()) for name, text in inputs().items()},
        "clocks": {x.symbol: int(x.predicted()) for x in ARMS},
        "symbols": symbols,
        "worker": worker,
    }


def audit(seal: lathe.Seal) -> str:
    lock = json.loads(LOCK.read_bytes())
    if freeze(lock["symbols"], lock["worker"]) != lock or any(
        digest(code) != lock["symbols"][key] for key, code in seal.bodies.items()
    ):
        raise ValueError("changed Zen 2 worker, arms or certified bytes")
    return str(lock["worker"])


def probe(tmp: Path, target: Path) -> None:
    actual = freeze(build(tmp, target), digest(target.read_bytes()))
    if json.loads(LOCK.read_bytes()) != actual:
        raise ValueError(
            "Zen 2 worker differs from measured compiler and linker output"
        )
