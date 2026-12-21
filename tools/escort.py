"""Price the validators' memory access orders with checked XOR reductions."""

import re
from hashlib import sha256
from pathlib import Path
from subprocess import check_output, run

import tide
from gate import BULK, ROOT
from utf8proof import DUAL, HERE, RAW, linked

HARNESS = HERE / "escort.c"
FILL = {"bare": "", "pad": "nop", "vec": "vpxor ymm8, ymm8, ymm8"}
FOLD = """
    vextracti128 xmm1, ymm0, 1
    vpxor xmm0, xmm0, xmm1
    vpsrldq xmm1, xmm0, 8
    vpxor xmm0, xmm0, xmm1
    vmovq rax, xmm0
"""


def inputs() -> dict[str, str]:
    return {
        str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
        for path in (HARNESS, HERE / "meter.h", tide.BASE, tide.EXT, Path(__file__))
    }


def reduce(source: str, name: str, pad: str) -> str:
    body = []
    for line in source.replace(RAW, name).splitlines():
        op = line.strip()
        if op.startswith(("vmovdqu ymm2, [rdi]", "vpand ymm6, ymm14, [")):
            line = "    vpxor ymm0, ymm0, " + op[op.index("[") :]
        elif op == "vptest ymm0, ymm0":
            line = FOLD
        elif op == "sete al":
            continue
        elif (
            re.match(r"v\w+ ", op)
            and "[" not in op
            and op not in ("vzeroupper", "vpxor ymm0, ymm0, ymm0")
        ):
            line = "    " + pad
        body.append(line)
    return "\n".join(body) + "\n"


def accesses(out: Path, symbol: str) -> list[str]:
    listing = check_output(
        [
            "objdump",
            "-Mintel",
            "--no-show-raw-insn",
            "-d",
            f"--disassemble={symbol}",
            out,
        ],
        text=True,
    )
    seq = []
    for row in listing.splitlines():
        if not re.match(r"^\s*[0-9a-f]+:", row):
            continue
        inst = " ".join(row.split(":", 1)[1].split())
        mnemonic = inst.split()[0]
        if "[" in inst and mnemonic.startswith("v"):
            address = inst.split("[")[1].split("]")[0]
            seq.append("constant" if "rip" in address else address)
        elif mnemonic.startswith("j"):
            seq.append(mnemonic)
        elif not mnemonic.startswith("v") and mnemonic not in ("nop", "sete"):
            seq.append(inst)
    if not any(entry.startswith("prefetcht0") for entry in seq):
        raise ValueError(f"no prefetch in {symbol}")
    return seq


def build(tmp: Path, out: Path, code: bytes) -> None:
    main = ".intel_syntax noprefix\n" + tide.BASE.read_text() + tide.EXT.read_text()
    sources = []
    for tag, text in [(RAW, main)] + [
        (k, reduce(main, k + "_one", pad)) for k, pad in FILL.items()
    ]:
        path = tmp / f"{tag}.S"
        path.write_text(text)
        sources.append(path)
    run(
        [
            *BULK,
            "gcc",
            "-O3",
            "-mavx2",
            "-Wall",
            "-Wextra",
            "-Werror",
            HARNESS,
            *sources,
            "-o",
            out,
        ],
        check=True,
    )
    image = linked(out, code)
    for name in (RAW, DUAL):
        original = accesses(out, name)
        for tag in FILL:
            symbol = name.replace(RAW, tag + "_one")
            image.function(symbol)
            if accesses(out, symbol) != original:
                raise ValueError(f"changed addresses in {symbol}")
