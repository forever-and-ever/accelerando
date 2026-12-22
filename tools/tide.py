"""Compare the two front positions and vary locality at fixed hint lead."""

from hashlib import sha256
from pathlib import Path
from subprocess import run

from gate import BULK, ROOT
from utf8proof import DUAL, HERE, LIB, RAW, linked

HARNESS = HERE / "tide.c"
EXT = LIB / "dual.S"
BASE = LIB / "avx2.S"


def inputs() -> dict[str, str]:
    return {
        str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
        for path in (HARNESS, HERE / "meter.h", BASE, EXT, Path(__file__))
    }


def build(tmp: Path, out: Path, code: bytes) -> None:
    head = ".intel_syntax noprefix\n" + BASE.read_text()
    body = EXT.read_text()
    unit, control = tmp / "standard.S", tmp / "shifted.S"
    unit.write_text(head + body)
    for value in (3521, 3584):
        body = body.replace(str(value), str(value + 4096))
    control.write_text((head + body).replace(RAW, "shifted"))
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
            unit,
            control,
            "-o",
            out,
        ],
        check=True,
    )
    image = linked(out, code)
    expected = image.function(DUAL)
    for value, shifted in ((-3584, -7680), (3521, 7617), (3584, 7680)):
        expected = expected.replace(
            value.to_bytes(4, "little", signed=True),
            shifted.to_bytes(4, "little", signed=True),
        )
    if image.function("shifted_dual") != expected or image.function(DUAL) == expected:
        raise ValueError("unexpected shift ablation")
