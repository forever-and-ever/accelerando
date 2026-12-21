"""Certify the two linked UTF-8 functions and their shared read-only tables."""

import json
from hashlib import sha256
from pathlib import Path
from subprocess import run

from gate import BULK, ROOT, STANDARD, check_axioms, lean
from linked import Image

LIB = ROOT / "crates/utf8/src"
HERE = ROOT / "calibration/utf8"
RAW = "accelerando_utf8"
AUTO = RAW + "_auto"
IMAGE = "92f557e888a5b940788a592d0b5ce9fe6efedf01065fb1f13ef3db4cc574501c"
QUERY = "302d8a0d04ed6fe1827ebf5620988ecc63069cf6a5993f4427afc1aca29e8d14"
NATIVE = "Accelerando.Utf8.checked._native.bv_decide.ax_1_6"

PURE = (
    "Store.Port.rival",
    "Joint.Overhang.exact_iff",
    "Joint.Overhang.Safe.least",
    "Utf8.mismatch.sound",
    "Utf8.laneOfUnsat",
    "Utf8.implements",
    "Utf8.machine",
    "Utf8.Text.linked",
    "Utf8.Factor.width",
    "Utf8.Factor.fits",
    "Utf8.Guard.linked",
    "Utf8.Guard.machine",
    "Utf8.Fresh.forced",
    "Utf8.Fresh.staircase",
    "Utf8.Fresh.regret",
    "Utf8.Fresh.serialBound",
    "Utf8.Fresh.pointwise",
    "Utf8.Fresh.sustained",
    "Utf8.Fresh.oneCall",
    "Utf8.Hot.exactLoad",
    "Utf8.Hot.deadline",
    "Utf8.Hot.optimum",
    "Utf8.Hot.one",
)
CHECKED = (
    "Utf8.mismatch.unsat",
    "Utf8.correct",
    "Utf8.traced",
    "Utf8.Guard.correct",
)


def audit(tmp: Path) -> bytes:
    source = tmp / "Utf8.lean"
    cnf, proof = tmp / "utf8.cnf", tmp / "utf8.lrat"
    source.write_text(
        "\n".join(
            [
                "import Accelerando.Results.Utf8.Hot",
                "import Accelerando.Results.Utf8.Serial",
                "import Accelerando.Results.Utf8.Planes",
                "import Accelerando.Bounds.Exposure",
                *(f"#print axioms Accelerando.{name}" for name in PURE + CHECKED),
                "open Accelerando.Utf8",
                f"#eval IO.FS.writeFile {json.dumps(str(cnf))} mismatch.cnf.dimacs",
                f"#eval IO.FS.writeFile {json.dumps(str(proof))} mismatch.proof",
                "#eval mismatch.check",
                "#eval IO.println (Lean.toJson Guard.bytes).compress",
                "",
            ]
        )
    )
    *facts, replay, wire = lean(source).replace("\n ", " ").splitlines()
    check_axioms(facts[: len(PURE)], PURE)
    for name, line in zip(CHECKED, facts[len(PURE) :], strict=True):
        prefix = f"'Accelerando.{name}' depends on axioms: ["
        if not line.startswith(prefix) or not line.endswith("]"):
            raise ValueError(f"missing native replay report for {name}")
        axioms = set(line[len(prefix) : -1].split(", "))
        if axioms - STANDARD != {NATIVE}:
            raise ValueError(f"unrecognized trust boundary: {line}")
    if replay != "true" or sha256(cnf.read_bytes()).hexdigest() != QUERY:
        raise ValueError("UTF-8 circuit or LRAT replay changed")
    code = bytes(json.loads(wire))
    if sha256(code).hexdigest() != IMAGE:
        raise ValueError("certified UTF-8 bytes changed")
    return code


def linked(binary: Path, code: bytes) -> Image:
    image = Image.read(binary)
    raw, auto = image.function(RAW), image.function(AUTO)
    base = image.symbols[RAW] - 256
    if (
        base < 0
        or (image.vma + base) % 64
        or len(raw) != 534
        or image.symbols[AUTO] != base + 790
        or image.text[base : base + 256] + raw + auto != code
    ):
        raise ValueError("linked UTF-8 tables, alignment or function bytes differ")
    return image


def exercise(tmp: Path, code: bytes) -> None:
    guard = tmp / "guard.o"
    run(
        [
            *BULK,
            "cc",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-O2",
            "-c",
            HERE / "guard.c",
            "-o",
            guard,
        ],
        check=True,
    )
    rust = ["rustc", "--edition=2024", "-O", "-Dwarnings", "-Cpanic=abort"]
    lib = tmp / f"lib{RAW}.rlib"
    run(
        [
            *rust,
            "--crate-type=rlib",
            f"--crate-name={RAW}",
            "--cfg",
            'feature="std"',
            LIB / "lib.rs",
            "-o",
            lib,
        ],
        check=True,
    )
    exe = tmp / "examine"
    run(
        [
            *rust,
            "--extern",
            f"{RAW}={lib}",
            "-C",
            f"link-arg={guard}",
            HERE / "examine.rs",
            "-o",
            exe,
        ],
        check=True,
    )
    linked(exe, code)
    run([*BULK, exe], check=True)


def certify(tmp: Path, elf: Path | None = None) -> bytes:
    code = audit(tmp)
    if elf is not None:
        linked(elf, code)
    else:
        exercise(tmp, code)
    return code
