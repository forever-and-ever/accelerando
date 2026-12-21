"""Certify the linked UTF-8 functions and their shared read-only tables."""

import json
import sys
from hashlib import sha256
from pathlib import Path
from subprocess import run

from gate import BULK, ROOT, STANDARD, check_axioms, lean
from linked import Image

LIB = ROOT / "crates/utf8/src"
HERE = ROOT / "calibration/utf8"
RAW = "accelerando_utf8"
AUTO = RAW + "_auto"
DUAL = RAW + "_dual"
IMAGE = "ac31567106efaf53f79afe0ce9ea145a9d78c36815db4c4b79cd88b99693b95a"
PREFIX = "92f557e888a5b940788a592d0b5ce9fe6efedf01065fb1f13ef3db4cc574501c"
QUERY = "302d8a0d04ed6fe1827ebf5620988ecc63069cf6a5993f4427afc1aca29e8d14"
NATIVE = "Accelerando.Utf8.checked._native.bv_decide.ax_1_6"

PURE = (
    "everyPrior",
    "Underwrite.insure",
    "Margin.weighted",
    "Margin.compete",
    "Joint.Pool.basin",
    "Joint.Pool.leeway",
    "Joint.Pool.Leeway.compete",
    "Joint.Pool.Leeway.weighted",
    "Joint.Sluice.couple",
    "Joint.Gear.price",
    "Joint.Clutch.cause",
    "Joint.Clutch.follows",
    "Joint.Pacer.couple",
    "Joint.Pacer.earliest",
    "Joint.Pacer.phase",
    "Joint.Pacer.Phase.regret",
    "Joint.Sluice.Fits.window",
    "Joint.Sluice.meets",
    "Joint.Sluice.causal",
    "Joint.Sluice.Rival.floor",
    "Joint.Sluice.slope",
    "Joint.Sluice.Rate.lift",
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
    "Utf8.Fresh.mandatory",
    "Utf8.Fresh.partition",
    "Utf8.Fresh.serialMix",
    "Utf8.Fresh.pipelineMix",
    "Utf8.Fresh.region",
    "Utf8.Fresh.expected",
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
    "Utf8.Hot.serialBound",
    "Utf8.Dual.linked",
    "Utf8.Dual.machine",
    "Utf8.Dual.policy",
    "Utf8.Dual.forced",
    "Utf8.Dual.pointwise",
    "Utf8.Dual.sustained",
    "Utf8.Dual.serialMix",
    "Utf8.Dual.pipelineMix",
    "Utf8.Dual.onlineMix",
    "Utf8.Dual.expected",
    "Utf8.Dual.stressed",
    "Utf8.Dual.interlock",
    "Utf8.Dual.adaptiveBound",
    "Utf8.Dual.saturation",
    "Utf8.Dual.peak",
    "Utf8.Dual.isolatedMix",
    "Utf8.Dual.response",
    "Quantile.capped",
    "Joint.Ambush.profile",
    "Joint.Ambush.volume",
    "Joint.Ambush.lottery",
    "Utf8.Dual.enters",
    "Utf8.Dual.faults",
    "Utf8.Dual.hiddenRisk",
)
CHECKED = (
    "Utf8.mismatch.unsat",
    "Utf8.correct",
    "Utf8.traced",
    "Utf8.Guard.correct",
    "Utf8.Dual.correct",
)


def audit(tmp: Path) -> bytes:
    source = tmp / "Utf8.lean"
    cnf, proof = tmp / "utf8.cnf", tmp / "utf8.lrat"
    source.write_text(
        "\n".join(
            [
                "import Accelerando.Core.Underwrite",
                "import Accelerando.Schedule.Meter",
                "import Accelerando.Results.Utf8.Hidden",
                "import Accelerando.Results.Utf8.Planes",
                "import Accelerando.Bounds.Exposure",
                *(f"#print axioms Accelerando.{name}" for name in PURE + CHECKED),
                "open Accelerando.Utf8",
                f"#eval IO.FS.writeFile {json.dumps(str(cnf))} mismatch.cnf.dimacs",
                f"#eval IO.FS.writeFile {json.dumps(str(proof))} mismatch.proof",
                "#eval mismatch.check",
                "#eval IO.println (Lean.toJson Dual.bytes).compress",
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
    if sha256(code).hexdigest() != IMAGE or sha256(code[:1362]).hexdigest() != PREFIX:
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
        or image.text[base : base + 256] + raw + auto != code[:1362]
    ):
        raise ValueError("linked UTF-8 tables, alignment or function bytes differ")
    if DUAL in image.symbols and (
        image.symbols[DUAL] != base + 1362 or image.function(DUAL) != code[1362:]
    ):
        raise ValueError("linked two-front UTF-8 function differs")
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
    linked(exe, code).function(DUAL)
    run([*BULK, exe], check=True, stdout=sys.stderr)


def certify(tmp: Path, elf: Path | None = None) -> bytes:
    code = audit(tmp)
    if elf is not None:
        if DUAL not in linked(elf, code).symbols:
            return code[:1362]
    else:
        exercise(tmp, code)
    return code


def receipt(tmp: Path, export: Path | None, code: bytes) -> dict[str, object]:
    query, proof = tmp / "utf8.cnf", tmp / "utf8.lrat"
    if export is not None:
        export.mkdir()
        for path in query, proof:
            (export / path.name).write_bytes(path.read_bytes())
    dual = {
        "model": "zen2/weir-v1 core + sluice",
        "implementation": "Accelerando.Utf8.Dual.validator",
        "competitor": "Accelerando.Utf8.Dual.Challenge (per batch) and Rivals (worst case)",
        "eligible": "64q bytes, aligned to 64, q ≥ 512; rate P/Q ≥ 8 ticks, transit ≤ 40P/Q",
        "sustained": "qP/Q ticks per independent fresh call, valid inputs or worst case",
        "serial": "≤ 1.10 × at ≥73 KiB mean and ≤5% of bytes in malformed calls",
        "policy": "one live bit per tick plus current releases; no price input",
        "corruption": "≤ 1.10 × in expectation at ≥73 KiB, ≤10% single faults with uniform line, causal rivals",
        "stress": "≤ 1.10 × at ≥128 KiB mean, ≤2% rejected volume and ≤5% price disadvantage",
    }
    return {
        "abi": "Linux x86-64 / System V AMD64 + AVX2",
        "contract": "RFC 3629 validity without error positions, any slice",
        "contract_sha256": sha256((ROOT / "semantics.md").read_bytes()).hexdigest(),
        "image_sha256": sha256(code).hexdigest(),
        "cnf_sha256": QUERY,
        "lrat_sha256": sha256(proof.read_bytes()).hexdigest(),
        "reduction": PURE,
        "native_replay": CHECKED,
        "extra_axiom": NATIVE,
        "symbols": {
            **({DUAL: dual} if len(code) > 1362 else {}),
            RAW: {
                "model": "zen2/weir-v1",
                "implementation": "Accelerando.Utf8.validator",
                "competitor": "Accelerando.Utf8.Fresh.Challenge (per batch) and Rivals (worst case)",
                "eligible": "64q bytes, aligned to 64, q ≥ 80; H ≤ 16 channels, L ≥ 9H ticks",
                "sustained": "qL/H ticks per independent fresh call",
                "single": "≤ 1.10 × optimum for q ≥ 223 on valid input or in worst case",
                "serial": "≤ 1.10 × at ≥32 KiB mean and ≤5% of bytes in malformed calls",
            },
            AUTO: {
                "model": "zen2/weir-v1",
                "implementation": "Accelerando.Utf8.Guard.validator",
                "competitor": "Accelerando.Utf8.Hot.Rival",
                "eligible": "512m bytes, aligned to 32, ASCII, m ≥ 1; L1 hits",
                "sustained": "8m + 1/2 ticks per independent hot call",
                "single": "≤ 1.10 × optimum for m ≥ 17",
                "serial": "≤ 1.10 × at ≥24 blocks per call on average",
            },
        },
    }


def report(code: bytes) -> None:
    print("UTF-8 · Linux x86-64 AVX2 · all lengths · Zen 2 weir-v1 model ticks")
    print(
        f"  {RAW}: fresh 64q bytes, aligned 64, q ≥ 80: qL/H per call (H ≤ 16, L ≥ 9H)"
    )
    print(f"  {AUTO}: hot 512m ASCII bytes, aligned 32, m ≥ 1: 8m + ½ per call")
    if len(code) > 1362:
        print(
            f"  {DUAL}: fresh 64q bytes, aligned 64, q ≥ 512: qP/Q per call (P ≥ 8Q, transit ≤ 40P/Q)"
        )
    print("  Sustained rates. The physical random-chain calibration failed.")
    print(f"  Native Lean LRAT replay · DIMACS sha256 {QUERY}")
