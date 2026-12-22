"""Certify the linked UTF-8 functions and their shared read-only tables."""

import json
import sys
from hashlib import sha256
from pathlib import Path
from subprocess import run

from gate import BULK, ROOT, STANDARD, check_axioms, lean
from linked import Image

# The original calibration and caller cohorts compile their frozen consumer.
LIB = ROOT / "evidence/utf8/v2/src"
CURRENT = ROOT / "evidence/utf8/v3/src"
RELEASE = ROOT / "crates/utf8/src"
HERE = ROOT / "calibration/utf8"
RAW = "accelerando_utf8"
AUTO = RAW + "_auto"
DUAL = RAW + "_dual"
BRAKE = RAW + "_brake"
MOSAIC = RAW + "_mosaic"
ADAPTIVE = "9948714900626c18d48e787ccba01ebf93775197e01e13057d425f85e660156f"
IMAGE = "e228bc4402e9cb983961be3f5a1f9312dfde4356165f36845b99ff1129b73f16"
PITCHES = {
    12: "5eaed7d4526a377970588faea46f088688ced412661e4318a661a420212b4fc7",
    16: "2d46bd7d9c6790958afe0ed9326cf392f6695cea2fd5b70c1c9bb967a1dbf4e2",
    28: IMAGE,
}
DEFAULT = 12
LEGACY = "ac31567106efaf53f79afe0ce9ea145a9d78c36815db4c4b79cd88b99693b95a"
PREFIX = "92f557e888a5b940788a592d0b5ce9fe6efedf01065fb1f13ef3db4cc574501c"
QUERY = "302d8a0d04ed6fe1827ebf5620988ecc63069cf6a5993f4427afc1aca29e8d14"
NATIVE = "Accelerando.Utf8.checked._native.bv_decide.ax_1_6"

PURE = (
    "everyPrior",
    "Underwrite.insure",
    "Margin.weighted",
    "Margin.compete",
    "Robust.exact",
    "Robust.covered",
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
    "Store.Port.replays",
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
    "Quantile.dominate",
    "Dominates.mean",
    "Dominates.tail",
    "PairTax.minimum",
    "PairTax.price",
    "PairTax.gini",
    "PairTax.sharp",
    "PairTax.regret",
    "Joint.Liability.dominates",
    "Joint.Liability.prior",
    "Joint.Liability.insure",
    "Joint.Liability.excess",
    "Joint.Liability.basin",
    "Joint.Liability.uniform",
    "Invoice.market",
    "Invoice.headroom",
    "Sustains.prices",
    "Sustains.linear",
    "Joint.Tripwire.extend",
    "Utf8.Brake.Squash.tripwire",
    "Utf8.Brake.Squash.serial",
    "Utf8.Brake.Squash.enters",
    "Utf8.Brake.Squash.liable",
    "Utf8.Brake.Squash.response",
    "Utf8.Brake.Squash.uniformRisk",
    "Utf8.Brake.Squash.basin",
    "Utf8.Brake.Squash.prior",
    "Utf8.Brake.Squash.insured",
    "Utf8.Brake.Squash.inversion",
    "Utf8.Brake.Squash.invoice",
    "Utf8.Brake.Squash.mixed",
    "Utf8.Brake.Squash.stressed",
    "Joint.Sluice.scatter",
    "ISA.Cursor.Enclave.equal",
    "Utf8.Hot.original",
    "Utf8.Brake.linked",
    "Utf8.Brake.machine",
    "Joint.Pacer.headway",
    "Joint.Pacer.premium",
    "Joint.Reorder.leash",
    "Joint.Leash.chain",
    "Joint.Scoreboard.Caption.collapse",
    "Zen2.Weir.synopsisOf",
    "Utf8.Brake.Fence.admitted",
    "Utf8.Brake.Fence.actual",
    "Utf8.Brake.Fence.earliest",
    "Utf8.Brake.Fence.splitRead",
    "Utf8.Brake.Fence.horizon",
    "Utf8.Brake.Fence.reversal",
    "Utf8.Brake.Squash.quote",
    "Utf8.Brake.Squash.Candidate.charges",
    "Utf8.Brake.Offline.inversion",
    "Joint.Pacer.deploy",
    "Joint.Cutover.causal",
    "Joint.Cutover.follows",
    "Joint.Cutover.generate",
    "Joint.Cutover.unique",
    "Joint.Dispatch.common",
    "Joint.Dispatch.localIssue",
    "Joint.Dispatch.shift",
    "Utf8.Brake.Squash.permit",
    "Utf8.Brake.Squash.paidHints",
    "Utf8.Brake.Squash.indistinguishable",
    "Utf8.Brake.Squash.resolution",
    "Utf8.Brake.Squash.stamp",
    "Utf8.Brake.Squash.projection",
    "Utf8.Brake.Squash.gates",
    "Utf8.Brake.Squash.verdict",
    "Utf8.Brake.Squash.driven",
    "Utf8.Brake.Squash.timed",
    "Utf8.Brake.Squash.launched",
    "Utf8.Brake.Squash.feedback",
    "Utf8.Brake.Squash.closed",
    "Utf8.Brake.Squash.drained",
    "Utf8.Brake.Squash.identifies",
    "Utf8.Brake.Squash.erasure",
    "Utf8.Brake.Squash.fly",
    "Utf8.Brake.Squash.Flight.included",
    "Utf8.Brake.Squash.saturation",
    "Utf8.Brake.Squash.peak",
    "Utf8.Brake.amount",
    "Utf8.Brake.issued",
    "Utf8.Brake.billed",
    "Utf8.Brake.delivered",
    "Utf8.Brake.admit",
    "Utf8.Brake.Offline.burst",
    "Utf8.Brake.Offline.response",
    "Utf8.Brake.length",
    "Utf8.Brake.Offline.schedule",
    "Utf8.Brake.Offline.enters",
    "Utf8.Brake.Offline.serial",
    "Utf8.Brake.Offline.saturation",
    "Utf8.Brake.Offline.peak",
    "Utf8.Brake.Offline.ceiling",
    "Utf8.Brake.isolated",
    "Utf8.Brake.Local.stops",
    "Utf8.Brake.retiredCount",
    "Utf8.Brake.Offline.profile",
    "Utf8.Brake.Offline.uniformRisk",
    "Utf8.Brake.Offline.prior",
    "Utf8.Brake.Offline.insured",
    "Utf8.Switch.linked",
    "Utf8.Switch.raw",
    "Utf8.Switch.brakeSame",
    "Utf8.Switch.machine",
    "Utf8.Switch.charge",
    "ISA.decode.agree",
    "Utf8.Mosaic.release",
    "Utf8.Mosaic.implements",
    "Utf8.Mosaic.linked",
    "Utf8.Mosaic.sweep",
    "Utf8.Mosaic.test",
    "Utf8.Mosaic.fork",
    "Utf8.Mosaic.journey",
    "Utf8.Mosaic.machine",
    "Utf8.Mosaic.raw",
    "Utf8.Mosaic.brakeSame",
    "Utf8.Mosaic.traced",
    "Utf8.Mosaic.charge",
    "Move.bursts",
    "Move.compress",
    "Joint.Scoreboard.Fare.loop",
    "Joint.Scoreboard.Fare.shrink",
    "Joint.Spool.procession",
    "Joint.Cadence.intake",
    "X86.Vex.observed",
    "Zen2.Weir.observed",
    "Utf8.Mosaic.Budget.scheduled",
    "Utf8.Mosaic.envelope",
    "Utf8.Mosaic.floor",
    "Utf8.Mosaic.charged",
    "Utf8.Mosaic.invoice",
    "Utf8.Mosaic.attain",
    "Utf8.Mosaic.Witness.service",
    "Utf8.Mosaic.reserveTicket",
    "Utf8.Mosaic.bursts",
    "Utf8.Mosaic.spaced",
    "Utf8.Mosaic.slow",
    "Utf8.Mosaic.narrow",
    "Utf8.Mosaic.anywhere",
    "Utf8.Mosaic.Example.accepted",
    "Utf8.Mosaic.Example.feasible",
    "Utf8.Mosaic.Gauge.linear",
    "Utf8.Mosaic.Gauge.exact",
    "Utf8.Mosaic.Gauge.capacity",
    "Utf8.Mosaic.Gauge.cached",
    "Utf8.Mosaic.Gauge.admits",
)
CHECKED = (
    "Utf8.mismatch.unsat",
    "Utf8.correct",
    "Utf8.traced",
    "Utf8.Guard.correct",
    "Utf8.Dual.correct",
    "Utf8.Brake.correct",
    "Utf8.Brake.Squash.optimum",
    "Utf8.Switch.correct",
    "Utf8.Switch.optimum",
    "Utf8.Mosaic.correct",
    "Utf8.Mosaic.dispatch",
    "Utf8.Mosaic.automatic",
    "Utf8.Mosaic.optimum",
    "Utf8.Mosaic.sustained",
    "Utf8.Mosaic.optimal",
    "Utf8.Mosaic.deadline",
    "Utf8.Mosaic.within",
    "Utf8.Mosaic.mixed",
    "Utf8.Mosaic.spread",
    "Utf8.Mosaic.constant",
    "Utf8.Mosaic.stressed",
    "Utf8.Mosaic.Example.keepsPace",
    "Utf8.Mosaic.Transit.ascii",
    "Utf8.Mosaic.Transit.saturates",
    "Utf8.Mosaic.Transit.finite",
    "Utf8.Mosaic.Transit.loses",
)


def audit(tmp: Path) -> tuple[bytes, bytes]:
    source = tmp / "Utf8.lean"
    cnf, proof = tmp / "utf8.cnf", tmp / "utf8.lrat"
    source.write_text(
        "\n".join(
            [
                "import Accelerando.Core.Underwrite",
                "import Accelerando.Core.Robust",
                "import Accelerando.Schedule.Meter",
                "import Accelerando.Results.Utf8.Switch",
                "import Accelerando.Results.Utf8.Mosaic.Gauge",
                "import Accelerando.Results.Utf8.Mosaic.Transit",
                "import Accelerando.Results.Utf8.Planes",
                "import Accelerando.Bounds.Exposure",
                *(f"#print axioms Accelerando.{name}" for name in PURE + CHECKED),
                "open Accelerando.Utf8",
                f"#eval IO.FS.writeFile {json.dumps(str(cnf))} mismatch.cnf.dimacs",
                f"#eval IO.FS.writeFile {json.dumps(str(proof))} mismatch.proof",
                "#eval mismatch.check",
                "#eval IO.println (Lean.toJson Dual.bytes).compress",
                "#eval IO.println (Lean.toJson ([Pitch.h12, .h16, .h28].map",
                "  fun z => ([z.lead, z.reach, z.drain, Brake.Squash.allowance z], Switch.bytes z))).compress",
                "#eval IO.println (Lean.toJson Mosaic.bytes).compress",
                "",
            ]
        )
    )
    *facts, replay, old, live, adaptive = lean(source).replace("\n ", " ").splitlines()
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
    legacy = bytes(json.loads(old))
    if (
        sha256(legacy).hexdigest() != LEGACY
        or sha256(legacy[:1362]).hexdigest() != PREFIX
    ):
        raise ValueError("frozen UTF-8 bytes changed")
    codes = {}
    for k, (rule, data) in zip(PITCHES, json.loads(live), strict=True):
        if rule != [k, reach(k), reach(k) + 12, allowance(k)]:
            raise ValueError("UTF-8 transit or drain changed")
        codes[k] = bytes(data)
    if {k: sha256(v).hexdigest() for k, v in codes.items()} != PITCHES:
        raise ValueError("checkpointed UTF-8 bytes changed")
    extended = bytes(json.loads(adaptive))
    if sha256(extended).hexdigest() != ADAPTIVE:
        raise ValueError("adaptive image changed")
    return extended, codes[28]


def reach(k: int) -> int:
    return min(40, 2 * k - 13)


def allowance(k: int) -> int:
    return reach(k) + 14 + max(58, 2 * k + 4)


def pitch(code: bytes) -> int | None:
    digest = sha256(code).hexdigest()
    if digest == ADAPTIVE:
        return 12
    return next((k for k, v in PITCHES.items() if v == digest), None)


def wire(image: Image, stem: str = RAW) -> bytes:
    raw, auto = image.function(stem), image.function(stem + "_auto")
    base = image.symbols[stem] - 256
    if (
        base < 0
        or (image.vma + base) % 64
        or len(raw) != 534
        or len(auto) != 572
        or image.symbols[stem + "_auto"] != base + 790
    ):
        raise ValueError("linked UTF-8 layout differs")
    data = image.text[base : base + 256] + raw + auto
    for name in (stem + "_dual", stem + "_brake", stem + "_mosaic"):
        if name in image.symbols:
            if image.symbols[name] != base + len(data):
                raise ValueError(f"unexpected entry address: {name}")
            data += image.function(name)
    return data


def linked(binary: Path, code: bytes) -> Image:
    image = Image.read(binary)
    data = wire(image)
    if BRAKE in image.symbols:
        if DUAL in image.symbols or pitch(data) is None or pitch(code) is None:
            raise ValueError("linked checkpointed UTF-8 function differs")
    elif sha256(data).hexdigest() != (LEGACY if DUAL in image.symbols else PREFIX):
        raise ValueError("linked UTF-8 tables or legacy function differs")
    return image


def assemble(
    tmp: Path, out: Path, code: bytes, source: str, extra: tuple[Path, ...] = ()
) -> Image:
    unit = tmp / "checkpoint.S"
    unit.write_text(
        ".intel_syntax noprefix\n"
        + (CURRENT / "avx2.S").read_text()
        + (CURRENT / "brake.S").read_text()
    )
    run(
        [
            *BULK,
            "gcc",
            "-mavx2",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-O3",
            "-iquote",
            tmp,
            HERE / source,
            unit,
            *extra,
            "-o",
            out,
        ],
        check=True,
    )
    image = linked(out, code)
    if pitch(wire(image)) != 28:
        raise ValueError("probe requires the 28-pair checkpoint")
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
            RELEASE / "lib.rs",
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
    if wire(linked(exe, code)) != code:
        raise ValueError("Rust crate does not link the selected validator")
    run([*BULK, exe], check=True, stdout=sys.stderr)


def certify(tmp: Path, elf: Path | None = None, *, archive: bool = False) -> bytes:
    code, control = audit(tmp)
    if elf is not None:
        return wire(linked(elf, code))
    exercise(tmp, code)
    return control if archive else code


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
    lead = pitch(code)
    live = lead is not None
    adaptive = sha256(code).hexdigest() == ADAPTIVE
    transit = reach(lead or 28)
    drain = transit + 12
    brake = {
        "model": dual["model"],
        "implementation": "Accelerando.Utf8.Mosaic.stream"
        if adaptive
        else "Accelerando.Utf8.Brake.validator",
        "entry": "Accelerando.Utf8.Mosaic.release"
        if adaptive
        else "Accelerando.Utf8.Switch.brakeSame",
        "competitor": dual["competitor"],
        "pitch": lead,
        "eligible": f"64q bytes, aligned to 64, q ≥ 512; rate P/Q ≥ 8 ticks, transit ≤ {transit}P/Q",
        "sustained": "qP/Q ticks per ready, independent fresh call, valid inputs or worst case",
        "price": f"max(service price, 8, transit/{transit}) ticks/line for this controller",
        "policy": "Cutover: service openings and resolved checkpoint failures; pay wrong-path work and resume after drain",
        "theorem": "Accelerando.Utf8.Brake.Squash.optimum",
        "serial": f"≤ (q+{drain})P/Q for one call, charging abandoned hints",
        "corruption": f"≤ 1.10 × mean at ≥{20 * allowance(lead or 28) - 1} lines for any mixture of a valid base and a uniform single faulty line; causal rivals",
        "skew": "Accelerando.Utf8.Brake.Squash.basin",
        **(
            {
                "sequential_cut": "Not optimal at transit 320, price 10: H = 28 beats all explicit H = 12 schedules by >10% for one valid call ≥256 KiB, 150 reorder entries. See Brake.Fence.reversal.",
                "mixed": "≤ 1.10 × mean at ≤5% rejected volume priced at rival rates; witness price no higher",
                "stress": "≤ 1.10 × at ≥64 KiB mean and ≤2% rejected volume, weighted by rival price, ≤5% price disadvantage",
            }
            if lead == 12
            else {}
        ),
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
        **(
            {
                "selector": "Accelerando.Utf8.Mosaic.dispatch",
                "control": {
                    "theorem": "Accelerando.Utf8.Mosaic.Transit",
                    "input": "32 MiB valid, aligned 64; 48 U+00E9 then 4000 spaces per 4 KiB",
                    "service": "10 ticks/line in each model",
                    "transit_100": "H12 ≤ 1.0001 × every rival for every nonempty ready batch",
                    "transit_320": "H28 beats every explicit H12 schedule by >10% at 150 reorder entries",
                },
            }
            if adaptive
            else {}
        ),
        "symbols": {
            **({BRAKE: brake} if live else {DUAL: dual} if len(code) > 1362 else {}),
            **(
                {
                    MOSAIC: {
                        "implementation": "Accelerando.Utf8.Mosaic.validator",
                        "theorem": "Accelerando.Utf8.Mosaic.correct",
                    }
                }
                if adaptive
                else {}
            ),
            RAW: {
                **({"entry": "Accelerando.Utf8.Mosaic.raw"} if adaptive else {}),
                "model": "zen2/weir-v1",
                "implementation": "Accelerando.Utf8.validator",
                "competitor": "Accelerando.Utf8.Fresh.Challenge (per batch) and Rivals (worst case)",
                "eligible": "64q bytes, aligned to 64, q ≥ 80; H ≤ 16 channels, L ≥ 9H ticks",
                "sustained": "qL/H ticks per independent fresh call",
                "single": "≤ 1.10 × optimum for q ≥ 223 on valid input or in worst case",
                "serial": "≤ 1.10 × at ≥32 KiB mean and ≤5% of bytes in malformed calls",
            },
            AUTO: {
                **(
                    {
                        "buffered": {
                            "model": "weir-v1 core + ideal sequential supply, offline",
                            "implementation": "Accelerando.Utf8.Mosaic.auto",
                            "theorem": "Accelerando.Utf8.Mosaic.optimal",
                            "competitor": "Accelerando.Utf8.Mosaic.Rival",
                            "eligible": "Profile at integral spacing s ≥ 2 (≥ 3 unless 32-byte aligned), peak B, N physical 64-byte lines, N ≥ 4(B+226), (W−33)s ≥ 2(B+226)",
                            "sustained": "sN ticks per independent valid call; initial transit + 32s + B + 245 once",
                            "spread": "Mosaic.spread: bounded cumulative calendar deficit iff sustained comparison against the relaxation",
                            "stress": "Mosaic.stressed: ≤ 1.10 × at ≤2.5% startup, ≤2% rejected cost and ≤5% aggregate service disadvantage on accepted work",
                            "transfer": "reflux failed against multi-front readers",
                            "example": "Mosaic.Example.keepsPace: 8196 ticks for unaligned 128 KiB; W=179, s=4, fill=450",
                        }
                    }
                    if adaptive
                    else {}
                ),
                "model": "zen2/weir-v1",
                "implementation": "Accelerando.Utf8.Mosaic.auto"
                if adaptive
                else "Accelerando.Utf8.Switch.validator"
                if live
                else "Accelerando.Utf8.Guard.validator",
                "competitor": "Accelerando.Utf8.Hot.Rival",
                "eligible": "512m bytes, aligned to 32, ASCII, m ≥ 1; L1 hits",
                "sustained": "8m + 1/2 ticks per independent hot call",
                "single": "≤ 1.10 × optimum for m ≥ 17",
                "serial": "≤ 1.10 × at ≥24 blocks per call on average",
            },
        },
    }


def report(code: bytes) -> None:
    adaptive = sha256(code).hexdigest() == ADAPTIVE
    print("UTF-8 · Linux x86-64 AVX2 · all lengths · Zen 2 weir-v1 model ticks")
    print(
        f"  {RAW}: fresh 64q bytes, aligned 64, q ≥ 80: qL/H per call (H ≤ 16, L ≥ 9H)"
    )
    print(f"  {AUTO}: hot 512m ASCII bytes, aligned 32, m ≥ 1: 8m + ½ per call")
    if adaptive:
        print(
            f"  {AUTO}: sequential circular supply, Profile-qualified: s ticks per line"
        )
        print(f"  {MOSAIC}: 128-byte probes with 256-byte validation on re-entry")
    if len(code) > 1362:
        lead = pitch(code)
        name = f"{BRAKE} (lead {lead})" if lead else DUAL
        transit = reach(lead or 28)
        print(
            f"  {name}: fresh 64q bytes, aligned 64, q ≥ 512: qP/Q per call (P ≥ 8Q, transit ≤ {transit}P/Q)"
        )
    print("  Sustained rates. The random-chain calibration failed.")
    if adaptive:
        print(
            "  The sequential bandwidth assumption failed against multi-front readers."
        )
    print(f"  Native Lean LRAT replay · DIMACS sha256 {QUERY}")
