"""Assemble the matched reader and three prefetch ablations."""

from hashlib import sha256
from pathlib import Path
from subprocess import run

from gate import BULK, ROOT
from utf8proof import HERE, LIB, RAW, linked

HARNESS = HERE / "wharf.c"
ASM = LIB / "avx2.S"
ARMS = {"blind": 0, "near8": 8, "far40": 40}


def inputs() -> dict[str, str]:
    return {
        str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
        for path in (HARNESS, HERE / "meter.h", ASM, Path(__file__))
    }


def ablate(text: str, lead: int) -> str:
    if not lead:
        return text.replace("prefetcht0 [rcx]", ".byte 15,31,0").replace(
            "prefetcht0 [rdi + rdx]", ".byte 15,31,64,0"
        )
    return text.replace("1600", str(64 * (lead + 1))).replace("1536", str(64 * lead))


def difference(raw: bytes, lead: int) -> bytes:
    if not lead:
        return raw.replace(b"\x0f\x18\x09", b"\x0f\x1f\x00").replace(
            b"\x0f\x18\x0c\x17", b"\x0f\x1f\x40\x00"
        )
    for i in (0, 1):
        raw = raw.replace(
            (64 * (24 + i)).to_bytes(4, "little"),
            (64 * (lead + i)).to_bytes(4, "little"),
        )
    return raw


def build(tmp: Path, out: Path, code: bytes) -> None:
    main = ".intel_syntax noprefix\n" + ASM.read_text()
    sources = []
    for symbol, body in [(RAW, main)] + [
        (tag, ablate(main, lead)) for tag, lead in ARMS.items()
    ]:
        unit = tmp / f"{symbol}.S"
        unit.write_text(body.replace(RAW, symbol))
        sources.append(unit)
    run(
        [
            *BULK,
            "cc",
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
    for tag, lead in ARMS.items():
        expected = difference(image.function(RAW), lead)
        if expected == image.function(RAW) or image.function(tag) != expected:
            raise ValueError(f"unexpected instruction changes in {tag}")
