"""Replay cost certificates and test processor models."""

import argparse
import json
import sys
from hashlib import sha256
from pathlib import Path
from subprocess import CalledProcessError, run
from tempfile import TemporaryDirectory

import arbitration
import arm
import braidstudy
import calls
import cascade
import cascadestudy
import ceiling
import census
import clockwork
import column
import crucible
import cycles
import dense
import escort
import factory
import fold
import forge
import forgestudy
import gauge
import graviton
import headroom
import hedge
import hedgestudy
import hotbench
import hotstudy
import indexbench
import indexstudy
import islands
import lathe
import maskbench
import maskstudy
import mixture
import neoverse as nv
import portstudy
import prep
import prepstudy
import rate
import recency
import reflux
import rust
import salvo
import sieve
import sievebench
import sievestudy
import sonar
import surface
import tandem
import telemetry
import tide
import transfer
import turn
import turnbench
import turnstudy
import utf8bench
import utf8proof
import utf8study
import validate
import wharf
import widen
import widenbench
import widenstudy
import wordbench
import wordstudy
from distinguish import diagnose
from gate import (
    EVIDENCE,
    ROOT,
    TARGET,
    Seal,
    assemble,
    build,
    certify,
    check_axioms,
    check_laws,
    lean,
)
from linked import Image
from validate import Model


def arguments() -> argparse.Namespace:
    parser = argparse.ArgumentParser(prog="accelerando", description=__doc__)
    commands = parser.add_subparsers(required=True, dest="command")
    commands.add_parser("list", help="list results")
    output = commands.add_parser(
        "emit", help="generate, assemble and certify A64 functions"
    ).add_subparsers(dest="result", required=True)
    patterns = output.add_parser("braid", help="generate 32-byte pattern fills")
    specs = patterns.add_mutually_exclusive_group(required=True)
    specs.add_argument("--cells", type=int, metavar="N", help="1…4096 pairs of vectors")
    specs.add_argument(
        "--word",
        metavar="PS…",
        help="also verify this order and the best order of the same mix",
    )
    patterns.add_argument("--json", action="store_true")
    patterns.add_argument("output", type=Path, metavar="NEW.S")
    emit = output.add_parser("mask")
    folds = output.add_parser("cascade", help="one word fold, or the complete set")
    folds.add_argument("--words", type=int, choices=cascade.LENGTHS, metavar="1..16")
    folds.add_argument("--op", choices=wordbench.OPS)
    folds.add_argument("--profile", choices=cascade.PROFILES)
    folds.add_argument("--json", action="store_true")
    folds.add_argument("output", type=Path, metavar="NEW.S")
    emit.add_argument("--op", choices=tuple(dense.OPS), required=True)
    emit.add_argument("--bytes", type=int, default=dense.SIZE, metavar="N")
    emit.add_argument(
        "--order",
        type=factory.parse,
        default=factory.index(factory.COLUMNS),
        help="number or comma-separated permutation of 0..15 (default: columns)",
    )
    emit.add_argument("--json", action="store_true")
    emit.add_argument("output", type=Path, metavar="NEW.S")
    profile = commands.add_parser(
        "gauge", help="check buffered UTF-8 timing eligibility"
    )
    profile.add_argument("file", type=Path)
    profile.add_argument("--offset", type=int, default=0, help="address modulo 64")
    profile.add_argument(
        "--room", type=int, required=True, help="resident 64-byte lines"
    )
    profile.add_argument("--table", action="store_true")
    history = commands.add_parser(
        "history", help="test store-history predictions for repeated XOR loops"
    )
    history.add_argument("--samples", type=Path)
    history.add_argument("--table", action="store_true")
    check = commands.add_parser(
        "check", help="check proofs, linked bytes, evidence and differential execution"
    )
    check.add_argument("--measure", type=Path, metavar="NEW.tsv")
    for name, description in (
        ("probe", "build a Linux measurement worker"),
        ("bounds", "replay the certified endpoints"),
        ("certify", "check a linked function or region and its axioms"),
        ("distinguish", "find incompatible predictions and ranking errors"),
        ("validate", "score recorded or new measurements"),
        ("calibrate", "sweep a clock parameter on its fit set"),
        ("measure", "measure on a Slurm timing worker"),
    ):
        cmd = commands.add_parser(name, help=description)
        proof = name in {"bounds", "certify"}
        results = ["raid5"]
        if proof or name in ("probe", "validate"):
            results.extend(
                (
                    "xor256",
                    "xor4096",
                    "mask",
                    "hot-mask",
                    "fold",
                    "cascade",
                    "hedge",
                    "turn",
                    "sieve",
                    "utf8",
                    "widen",
                    "crucible",
                    "lathe",
                    "braid",
                    "prep",
                )
            )
        if proof:
            results.extend(("sad16", "json-prefix"))
        cmd.add_argument("result", choices=results)
        if proof:
            cmd.add_argument(
                "--bytes", type=int, metavar="N", help="mask size (default: 8192)"
            )
            cmd.add_argument(
                "--target", choices=["zen2", *nv.CORES, "aarch64", "x86_64"]
            )
        elif name in {"validate", "distinguish"}:
            cmd.add_argument(
                "--target", choices=["zen2", *nv.CORES, *braidstudy.DEPTHS]
            )
        if name in {"bounds", "certify", "validate"}:
            cmd.add_argument("--model", type=Model, choices=list(Model))
            cmd.add_argument(
                "--clock",
                choices=("issue-v1", "banks-v1", "weave-v1"),
                help="AArch64 schedule model",
            )
        if proof:
            cmd.add_argument(
                "--scope",
                choices=["region", "function"],
                help="inline region (RAID default) or full ABI function, through return",
            )
        if name == "probe":
            cmd.add_argument(
                "--dav1d", type=Path, help="dav1d 1.5.3 source for prep controls"
            )
            cmd.add_argument(
                "--target",
                choices=[*nv.CORES, "zen2", *braidstudy.DEPTHS],
                required=True,
            )
            cmd.add_argument(
                "--cohort",
                choices=[
                    graviton.PILOT,
                    *prepstudy.COHORTS,
                    "anchor",
                    "lapse",
                    *nv.SUITES,
                    *cycles.CALIBRATION,
                    *arbitration.EXPERIMENTS,
                    "loops",
                    "grid",
                    "sonar",
                    "hammer",
                    "battery",
                    *sievestudy.COHORTS,
                    *utf8study.COHORTS,
                    *widenstudy.COHORTS,
                ],
            )
            cmd.add_argument("output", type=Path, metavar="NEW_ELF")
        elif name == "certify":
            cmd.add_argument("--elf", type=Path, help="unstripped object or executable")
            cmd.add_argument("--json", action="store_true")
            cmd.add_argument(
                "--export-query",
                type=Path,
                metavar="NEW_DIR",
                help="write UTF-8 DIMACS and LRAT",
            )
            cmd.add_argument(
                "--panel",
                metavar="SYMBOL",
                help="check a mask loop, selector or pattern fill in --elf",
            )
            cmd.add_argument(
                "--op", choices=tuple(dense.OPS), help="operation required of --panel"
            )
        elif name == "validate":
            cmd.add_argument("--samples", type=Path)
            cmd.add_argument(
                "--cohort",
                choices=[
                    *prepstudy.COHORTS,
                    "sonar",
                    "hammer",
                    "battery",
                    *sievestudy.COHORTS,
                    *utf8study.COHORTS,
                    *widenstudy.COHORTS,
                ],
            )
            cmd.add_argument("--table", action="store_true")
        elif name == "calibrate":
            cmd.add_argument(
                "--model",
                type=Model,
                choices=[Model.V2, Model.V3, Model.V4],
                default=Model.V4,
            )
        elif name == "measure":
            cmd.add_argument("measure", type=Path, metavar="NEW.tsv")
    args = parser.parse_args()
    if args.command == "gauge":
        return args
    if args.command == "emit":
        if args.result == "cascade" and (args.op is None) != (args.words is None):
            parser.error("specify --op and --words together")
        if args.result == "cascade" and args.profile and not args.words:
            parser.error("--profile selects one --op and --words combination")
        return args
    cohort = getattr(args, "cohort", None)
    if getattr(args, "result", None) == "prep":
        if (
            args.target not in (None, "neoverse-v3")
            or getattr(args, "scope", None) == "region"
            or any(
                getattr(args, f, None) is not None
                for f in ("bytes", "op", "panel", "clock", "model", "export_query")
            )
            or (cohort and cohort not in prepstudy.COHORTS)
        ):
            parser.error("prep uses the neoverse-v3 function contract")
        args.cohort = cohort or "panel"
        if args.command == "probe" and (args.dav1d is not None) != (
            args.cohort in ("panel", "pressure")
        ):
            parser.error(
                "--dav1d PATH is required only for prep panel and pressure probes"
            )
        return args
    if getattr(args, "dav1d", None) or cohort in prepstudy.COHORTS:
        parser.error("use prep with --dav1d or this cohort")
    if getattr(args, "result", None) == "utf8":
        if (
            args.target not in (None, "zen2")
            or (cohort and cohort not in utf8study.COHORTS)
            or getattr(args, "bytes", None) is not None
            or getattr(args, "clock", None)
            or getattr(args, "model", None)
            or getattr(args, "scope", None) == "region"
            or getattr(args, "panel", None) is not None
            or getattr(args, "op", None)
        ):
            parser.error(
                "utf8 uses Zen 2 functions and optional OTLP, Arrow or memory controls"
            )
        return args
    if getattr(args, "export_query", None):
        parser.error("--export-query requires certify utf8")
    if getattr(args, "result", None) == "braid":
        if (
            args.target not in (None, "aarch64", *braidstudy.DEPTHS)
            or getattr(args, "bytes", None) is not None
            or getattr(args, "clock", None)
            or getattr(args, "model", None)
            or getattr(args, "scope", None) == "region"
            or getattr(args, "op", None)
            or (getattr(args, "panel", None) is not None and not args.elf)
            or (
                cohort
                and (args.command != "probe" or cohort not in ("anchor", "lapse"))
            )
            or (getattr(args, "samples", None) and args.target not in braidstudy.DEPTHS)
        ):
            parser.error(
                "braid uses AAPCS64; for probe or --samples set --target c7g.medium, c8g.medium or c9g.medium"
            )
        return args
    if getattr(args, "target", None) in braidstudy.DEPTHS or cohort in (
        "anchor",
        "lapse",
    ):
        parser.error("this target or cohort selects braid")
    if (
        getattr(args, "panel", None) is not None
        or getattr(args, "op", None) is not None
    ) and (args.result != "mask" or not (args.panel and args.op and args.elf)):
        parser.error("use certify mask --panel SYMBOL --op OP --elf FILE")
    if getattr(args, "result", None) == "lathe":
        if (
            args.target not in (None, "zen2")
            or cohort
            or getattr(args, "bytes", None) is not None
            or getattr(args, "clock", None)
            or getattr(args, "model", None)
            or getattr(args, "scope", None) == "region"
        ):
            parser.error("lathe uses a Zen 2 function and one cohort")
        return args
    if args.command == "probe" and args.target == "zen2":
        parser.error("only lathe and utf8 support probe --target zen2")
    production = {
        "sieve": tuple(sievestudy.COHORTS),
        "widen": tuple(widenstudy.COHORTS),
        "crucible": ("hammer", "battery"),
    }
    if getattr(args, "result", None) in production:
        if (
            args.target not in (None, "neoverse-v3")
            or getattr(args, "bytes", None) is not None
            or getattr(args, "clock", None)
            or getattr(args, "model", None)
            or getattr(args, "scope", None) == "region"
            or (cohort and cohort not in production[args.result])
            or (
                not cohort
                and (args.command == "probe" or getattr(args, "samples", None))
            )
        ):
            parser.error(
                f"{args.result} uses a neoverse-v3 function; specify --cohort for probe or --samples"
            )
        return args
    for result, options in production.items():
        if cohort in options:
            parser.error(f"{cohort} selects {result}")
    if getattr(args, "cohort", None) == "sonar" and args.result != "turn":
        parser.error("sonar is a turn cohort")
    if getattr(args, "result", None) in {"mask", "hot-mask"}:
        if (
            args.target not in (None, "neoverse-v3")
            or getattr(args, "model", None)
            or getattr(args, "clock", None) not in (None, "weave-v1")
            or getattr(args, "cohort", None)
            or getattr(args, "scope", None) == "region"
        ):
            parser.error(
                "mask uses weave-v1, AAPCS64 function, neoverse-v3, one cohort"
            )
        if getattr(args, "bytes", None) is None:
            args.bytes = dense.SIZE
        if args.result == "hot-mask" and args.bytes != dense.SIZE:
            parser.error("hot-mask uses 8192 bytes")
        return args
    if (
        getattr(args, "bytes", None) is not None
        or getattr(args, "clock", None) == "weave-v1"
    ):
        parser.error("--bytes and weave-v1 are for mask")
    if getattr(args, "result", None) in {"fold", "cascade", "hedge", "turn"}:
        if (
            args.target not in (None, "neoverse-v3")
            or getattr(args, "model", None)
            or getattr(args, "clock", None)
            or (
                getattr(args, "cohort", None) is not None
                and (args.result != "turn" or args.cohort != "sonar")
            )
            or getattr(args, "scope", None) == "region"
        ):
            parser.error(f"{args.result} uses an AAPCS64 function on neoverse-v3")
        return args
    if getattr(args, "result", None) == "xor4096":
        if (
            args.target not in (None, "neoverse-v3")
            or getattr(args, "model", None)
            or getattr(args, "clock", None) not in (None, "banks-v1")
            or getattr(args, "cohort", None)
            or getattr(args, "scope", None) == "region"
        ):
            parser.error(
                "xor4096 uses banks-v1, AAPCS64 function, neoverse-v3, one cohort"
            )
        return args
    if getattr(args, "result", None) == "xor256":
        if args.target not in (None, "neoverse-v3") or getattr(args, "model", None):
            parser.error("xor256 uses --clock on neoverse-v3")
        if getattr(args, "scope", None) == "region":
            parser.error("xor256 has a function contract")
        if args.command == "probe":
            args.cohort = args.cohort or "grid"
            if args.cohort not in (
                *cycles.CALIBRATION,
                *arbitration.EXPERIMENTS,
                "loops",
                "grid",
            ):
                parser.error("not an xor256 cohort")
        else:
            args.clock = args.clock or "banks-v1"
        return args
    if getattr(args, "clock", None):
        parser.error("--clock is for xor256, xor4096 and mask")
    if args.command in {"validate", "distinguish"}:
        args.target = args.target or "zen2"
    if args.command == "probe":
        args.cohort = args.cohort or "trial"
        if args.cohort not in (graviton.PILOT, *nv.SUITES):
            parser.error("not a raid5 cohort")
    if args.command in {"bounds", "certify"}:
        if args.result in {"sad16", "json-prefix"}:
            target = "aarch64" if args.result == "sad16" else "x86_64"
            if args.target not in (None, target) or args.scope == "region":
                parser.error(f"use --scope function for {args.result} on {target}")
            args.scope, args.target = "function", target
        else:
            if args.target in {"aarch64", "x86_64"}:
                parser.error("select zen2, neoverse-v2 or neoverse-v3 for raid5")
            args.scope = args.scope or "region"
            args.target = args.target or "zen2"
    if getattr(args, "scope", None) == "function" and args.model:
        parser.error("function receipts fix the objective; omit --model")
    if getattr(args, "target", None) in nv.CORES:
        if (
            args.command == "probe"
            and args.target == "neoverse-v2"
            and args.cohort == graviton.PILOT
        ):
            parser.error("the v1 pilot ran on neoverse-v3")
    elif args.command == "validate":
        args.model = args.model or Model.V4
    elif args.command in {"bounds", "certify"} and args.model:
        parser.error("Zen 2 replays all revisions together; omit --model")
    return args


def report(seal: Seal) -> None:
    p = seal.prices
    print(
        f"raid5  region  {len(seal.region)} bytes  SHA-256 {sha256(seal.region).hexdigest()}"
    )
    print("Accelerando.Raid5.Eligible: adaptive reads; full x86 refinement assumed")
    for i, (cost, span) in enumerate(p.clocks, 1):
        print(
            f"{TARGET}/hot-v{i}  lower = upper = {cost} cycles  (read floor {cost}, write floor {seal.write_floors[i - 1]}, span {span})"
        )


def neoverse(tmp: Path, args: argparse.Namespace) -> bool:
    core = nv.CORES.index(args.target)
    if args.command == "probe":
        graviton.probe(tmp, args.cohort, args.output)
        return True
    if args.command == "distinguish":
        pilot = arm.replay(tmp)
        cert = nv.replay(tmp)
        launches = graviton.archive(pilot, cert)
        graviton.collision(tmp, launches)
        graviton.rankings(tmp, cert, launches)
        print(graviton.ablations(cert, launches), end="")
        return True
    selected = args.model
    samples = getattr(args, "samples", None)
    sample = (samples, graviton.identify(samples, core)) if samples else None
    if not selected and sample and sample[1] == graviton.PILOT:
        selected = Model.V1
    revisions: dict[str, nv.Revision | None] = {
        rev.version(core): rev for rev in nv.Revision
    }
    if core == 0:
        revisions["hot-v1"] = None
    if selected and selected not in revisions:
        raise ValueError(f"{args.target} has no {selected} model")
    revision = revisions[selected] if selected else nv.LATEST
    if args.command == "validate":
        return graviton.validate(tmp, core, revision, sample, table=args.table)
    path = args.elf.absolute() if getattr(args, "elf", None) else None
    if revision is None:
        pilot = arm.certify(tmp, path or arm.assemble(tmp, probe=False))
        if getattr(args, "json", False):
            print(json.dumps(pilot.receipt(), indent=2))
        else:
            pilot.report()
    else:
        cert = nv.certify(tmp, path)
        if getattr(args, "json", False):
            print(json.dumps(cert.receipt(revision), indent=2))
        else:
            cert.report(core, revision)
    return True


def copy_probe(path: Path, output: Path) -> None:
    with output.open("xb") as out:
        out.write(path.read_bytes())
    output.chmod(0o700)


def masks(tmp: Path, args: argparse.Namespace) -> bool:
    hot = args.result == "hot-mask"
    if hot:
        seal = hotbench.certify(tmp, getattr(args, "elf", None))
    elif getattr(args, "panel", None):
        seal = dense.admit(tmp, args.elf, args.panel, args.op, args.bytes)
    else:
        seal = dense.certify(tmp, args.bytes, getattr(args, "elf", None))
        if args.bytes == dense.SIZE:
            seal.replay()
    if args.command == "probe":
        worker = hotbench.worker if hot else maskbench.worker
        copy_probe(worker(tmp, seal), args.output)
    elif args.command == "validate":
        compare = hotstudy.compare if hot else maskstudy.compare
        results = compare(seal, args.samples)
        results.report(table=args.table)
        return not results.forecast().misses
    elif getattr(args, "json", False):
        print(json.dumps(seal.result, indent=2))
    else:
        seal.report()
    return True


def wide(tmp: Path, args: argparse.Namespace) -> bool:
    seal = salvo.certify(tmp, getattr(args, "elf", None))
    seal.replay()
    if args.command in {"probe", "validate"}:
        bodies = tandem.roster(seal, dense.certify(tmp, 512))
        if args.command == "probe":
            copy_probe(tandem.worker(tmp, bodies), args.output)
            return True
        results = tandem.compare(seal, bodies, args.samples)
        results.report(table=args.table)
        return not results.forecast().misses
    if getattr(args, "json", False):
        print(json.dumps(seal.result, indent=2))
    else:
        seal.report()
    return True


def waves(tmp: Path, args: argparse.Namespace) -> bool:
    seal = cascade.certify(tmp, getattr(args, "elf", None))
    seal.replay()
    if args.command == "probe":
        copy_probe(seal.worker(tmp), args.output)
        return True
    if args.command == "validate":
        trial = cascadestudy.compare(seal, args.samples)
        trial.report(table=args.table)
        return trial.passes()
    if args.command == "emit":
        name = (
            cascade.symbol(args.profile or "ports", args.op, args.words)
            if args.words
            else None
        )
        seal.emit(args.output, name)
        seal.result["emitted"] = [name] if name else list(seal.bodies)
    if getattr(args, "json", False):
        print(json.dumps(seal.result, indent=2))
    else:
        seal.report()
    return True


def words(tmp: Path, args: argparse.Namespace) -> bool:
    seal = fold.certify(tmp, getattr(args, "elf", None))
    seal.replay()
    if args.command == "probe":
        copy_probe(wordbench.worker(tmp, seal.bodies), args.output)
    elif args.command == "validate":
        trial = wordstudy.compare(seal, args.samples)
        trial.report(table=args.table)
        return trial.passes()
    elif getattr(args, "json", False):
        print(json.dumps(seal.result, indent=2))
    else:
        seal.report()
    return True


def bitmap(tmp: Path, args: argparse.Namespace) -> bool:
    if args.command == "probe":
        if args.cohort in arbitration.EXPERIMENTS:
            path = tmp / "probe"
            recency.worker(path, args.cohort)
        elif args.cohort == "grid":
            surface.certify(tmp).replay()
            path = tmp / "grid"
        elif args.cohort == "loops":
            clockwork.certify(tmp).replay()
            path = tmp / "worker"
        else:
            path = tmp / "pilot"
            rate.link(path, cycles.experiments(args.cohort))
        copy_probe(path, args.output)
        return True
    if args.clock == "banks-v1":
        atlas = surface.certify(tmp, getattr(args, "elf", None))
        atlas.replay()
        if args.command == "validate":
            return surface.validate(atlas, args.samples, table=args.table)
        if getattr(args, "json", False):
            print(json.dumps(atlas.result, indent=2))
        else:
            atlas.report()
        return True
    seal = clockwork.certify(tmp, getattr(args, "elf", None))
    seal.replay()
    if args.command == "validate":
        return cycles.validate(seal, args.samples, table=args.table)
    if getattr(args, "json", False):
        print(json.dumps(seal.result, indent=2))
    else:
        seal.report()
    return True


def main(tmp: Path) -> bool:
    args = arguments()
    if args.command == "gauge":
        if not args.file.is_file():
            raise ValueError("expected a regular UTF-8 file")
        snapshot = tmp / "input"
        with args.file.open("rb") as source:
            snapshot.write_bytes(source.read(32 << 20))
        build()
        return gauge.report(snapshot, args.offset, args.room, table=args.table)
    if args.command == "list":
        print("Time · ABI functions · level 6 or higher")
        print("prep  neoverse-v3/cast-v1 + kiln-v1  kernels/prep/prep.S  AV1 64×64")
        print(
            "utf8  zen2/weir-v1  crates/utf8/src  hot ASCII, buffered and fresh streams"
        )
        print(f"braid  {braidstudy.MODEL}  emit braid  AAPCS64  32-byte patterns")
        print(f"lathe  {lathe.MODEL}  crates/widen/src/lathe.S  ≥16 sectors, aligned")
        print(f"crucible  {crucible.MODEL}  crates/widen/src/strip.S  32…65528 sectors")
        print(f"widen  {widen.MODEL}  crates/widen/src/widen.S  ≥26 sectors")
        print(f"sieve  {sieve.MODEL}  crates/sieve/src/sieve.S  ≥176 sectors")
        print(
            f"turn  {turn.TARGET}/rotor-v1 × rotor-direct  kernels/fold/turn.S  14 words"
        )
        print("hedge  anvil-v2/ports × triad-v1  kernels/fold/hedge.S  16 words")
        print(f"cascade  {cascade.NAMESPACE}  emit cascade  1…16 words")
        print(
            f"fold  {fold.TARGET}/cone-v1 + relay-v1  kernels/fold/words.S  8,12,16 words"
        )
        print(f"hot-mask  {dense.NAMESPACE}  kernels/dense/hot.S  8192 bytes")
        print(f"xor4096  {salvo.NAMESPACE}  kernels/bitset/xor4096.S")
        print(
            f"mask  {dense.NAMESPACE}  kernels/dense/mask.S  --bytes 512…33553920 by 512"
        )
        print(
            f"xor256  {surface.NAMESPACE}  kernels/bitset/xor256.S + calibration/schedule/stock.S"
        )
        print(f"xor256  {clockwork.NAMESPACE}  --clock issue-v1")
        print(f"Time · level 7 · {surface.QUEUE}  xor256_scalar  in xor256 --json")
        print("Other objectives · function (--scope function)")
        for call in (calls.scanner(), calls.sad(), calls.zen(), calls.arm()):
            for clock in call.models:
                sources = str(call.source.relative_to(ROOT))
                if call.result == "json-prefix":
                    sources += " + kernels/json/short.S"
                print(f"{call.result}  {clock.id}  {sources}")
        print("Region (--scope region)")
        print(
            f"raid5  {TARGET}/hot-v1, hot-v2, hot-v3, hot-v4  kernels/raid5/rebuild.S"
        )
        print(f"raid5  {arm.TARGET}  kernels/raid5/aarch64/rebuild.S")
        for core, target in enumerate(nv.CORES):
            clocks = ", ".join(r.version(core) for r in nv.Revision)
            print(
                f"raid5  accelerando/aarch64/{target}/{clocks}  kernels/raid5/aarch64/rebuild256.S"
            )
        return True
    if args.command == "check":
        rust.gate("verify")
    targets = ("Historical",) if args.command == "check" else ()
    build(*targets)
    if getattr(args, "result", None) == "prep":
        if args.command == "probe":
            path = prep.probe(tmp, args)
            copy_probe(path, args.output)
            print(f"{args.output}  SHA-256 {sha256(path.read_bytes()).hexdigest()}")
            return True
        if args.command == "validate":
            return prepstudy.validate(args.cohort, args.samples, table=args.table)
        result = prep.certify(tmp, getattr(args, "elf", None))
        if getattr(args, "json", False):
            print(json.dumps(result, indent=2))
        else:
            print("prep64  AAPCS64 function  140 bytes  1058 instructions")
            print("Independent calls: cast-v1 256 ticks, kiln-v1 2304/8 = 288 ticks")
            print("A64 projection assumed. Hardware tests: validate prep")
        return True
    if getattr(args, "result", None) == "utf8":
        code = utf8proof.certify(
            tmp,
            getattr(args, "elf", None),
            archive=args.command == "probe" and args.cohort == "leads",
        )
        if args.command == "probe":
            utf8study.locked()
            binary = tmp / "worker"
            if args.cohort == "reflux":
                reflux.build(tmp, binary, code)
            elif args.cohort == "islands":
                islands.build(tmp, binary, code)
            elif args.cohort == "relay":
                utf8study.relay.locked()
                utf8study.relay.build(tmp, binary, code)
            elif args.cohort == "leads":
                utf8study.leads.locked()
                utf8study.leads.build(tmp, binary, code)
            elif args.cohort == "gears":
                utf8study.gears.locked()
                utf8study.gears.build(tmp, binary, code)
            elif args.cohort == "faults":
                utf8proof.assemble(tmp, binary, code, "faults.c")
            elif args.cohort in ("column", "brake"):
                column.build(tmp, binary, code, brake=args.cohort == "brake")
            elif args.cohort == "escort":
                escort.build(tmp, binary, code)
            elif args.cohort == "tide":
                tide.build(tmp, binary, code)
            elif args.cohort == "wharf":
                wharf.build(tmp, binary, code)
            elif args.cohort:
                telemetry.worker(
                    tmp,
                    utf8study.LOGS[args.cohort],
                    binary,
                    code,
                    guarded=args.cohort.startswith("matched-"),
                )
            else:
                utf8bench.build(tmp, binary, code)
            copy_probe(binary, args.output)
        elif args.command == "validate":
            if args.cohort == "reflux":
                return reflux.score(args.samples, table=args.table)
            if args.cohort == "islands":
                passed = islands.score(args.samples, table=args.table)
                if args.samples is None:
                    mixture.audit(tmp)
                return passed
            if args.cohort == "relay":
                return utf8study.relay_score(args.samples, table=args.table)
            if args.cohort == "leads":
                return utf8study.lead_score(args.samples, table=args.table)
            if args.cohort == "gears":
                return utf8study.gears.validate(
                    utf8study.frozen, args.samples, table=args.table
                )
            if args.cohort == "faults":
                return utf8study.faults(args.samples, table=args.table)
            if args.cohort in ("column", "brake"):
                return utf8study.columns(
                    args.samples, table=args.table, brake=args.cohort == "brake"
                )
            if args.cohort == "escort":
                utf8study.transfer(args.samples, table=args.table)
                return True
            if args.cohort == "tide":
                return utf8study.offsets(args.samples, table=args.table)
            if args.cohort == "wharf":
                return utf8study.pier(args.samples, table=args.table)
            if args.cohort:
                utf8study.locked()
                target = utf8study.LOGS[args.cohort]
                prefix = "matched" if args.cohort.startswith("matched-") else "adapt"
                data = utf8study.requests(target, prefix, args.samples)
                print("OTLP · paired wall time / Accelerando · std basic compat detail")
                utf8study.show_requests(target, data, args.table)
                return True
            return utf8study.compare(tmp, args.samples, table=args.table)
        else:
            stamp = utf8proof.receipt(tmp, getattr(args, "export_query", None), code)
            if getattr(args, "json", False):
                print(json.dumps(stamp, indent=2))
            else:
                utf8proof.report(code)
        return True
    if getattr(args, "result", None) == "braid":
        if args.command == "emit":
            if args.cells is not None and not 1 <= args.cells <= 4096:
                raise ValueError("expected 1 to 4096 cells")
            order = args.word.lower() if args.word is not None else "p" * args.cells
            braid = braidstudy.emit(tmp, order, args.output)
        elif args.command == "probe" and args.cohort:
            calibration = tmp / "transfer"
            if args.cohort == "anchor":
                transfer.anchor(tmp, calibration)
            else:
                transfer.lapse(tmp, calibration)
            copy_probe(calibration, args.output)
            return True
        else:
            braid = braidstudy.certify(
                tmp, getattr(args, "elf", None), getattr(args, "panel", None)
            )
        if args.command == "probe":
            if braid.worker is None:
                raise ValueError("missing pattern worker")
            copy_probe(braid.worker, args.output)
        elif args.command == "validate":
            results = braidstudy.compare(args.target, args.samples)
            for audit in results:
                audit.report(table=args.table)
            return all(t.passed() for t in results)
        elif getattr(args, "json", False):
            print(json.dumps(braid.result, indent=2))
        else:
            braid.report()
        return True
    if getattr(args, "result", None) == "cascade":
        return waves(tmp, args)
    if args.command == "emit":
        item = factory.Recipe(args.op, args.bytes, args.order)
        generated = factory.emit(tmp, item, args.output)
        if args.json:
            print(json.dumps(generated.result, indent=2))
        else:
            generated.report()
        return True
    if args.command == "history":
        return recency.run(tmp, args.samples, table=args.table)
    if getattr(args, "result", None) in {"mask", "hot-mask"}:
        return masks(tmp, args)
    if getattr(args, "result", None) == "lathe":
        stamp = lathe.certify(tmp, getattr(args, "elf", None))
        if args.command == "probe":
            binary = tmp / "worker"
            indexbench.audit(stamp)
            indexbench.probe(tmp, binary)
            copy_probe(binary, args.output)
        elif args.command == "validate":
            trials = indexstudy.compare(stamp, args.samples)
            for trial in trials:
                trial.report(table=args.table)
            return all(x.passed() for x in trials)
        elif getattr(args, "json", False):
            print(json.dumps(stamp.result, indent=2))
        else:
            stamp.report()
        return True
    if getattr(args, "result", None) == "crucible":
        proof = crucible.certify(tmp, getattr(args, "elf", None))
        if args.command == "probe":
            binary = tmp / "worker"
            if args.cohort == "battery":
                ceiling.probe(tmp, binary)
                expected = ceiling.CONTROL
            else:
                forge.probe(tmp, binary)
                expected = crucible.SYMBOLS
            if clockwork.matches(binary, proof.result["symbols"], expected) != list(
                expected
            ):
                raise ValueError("incomplete Crucible worker")
            copy_probe(binary, args.output)
        elif args.command == "validate":
            success = True
            if args.cohort in (None, "battery"):
                for trial in headroom.compare(proof, args.samples):
                    trial.report(table=args.table)
                    success &= trial.passed()
            if args.cohort in (None, "hammer"):
                for host in forgestudy.compare(proof, args.samples):
                    host.report(table=args.table)
                    success &= host.passed()
            return success
        elif getattr(args, "json", False):
            print(json.dumps(proof.result, indent=2))
        else:
            proof.report()
        return True
    if getattr(args, "result", None) == "widen":
        cast = widen.certify(tmp, getattr(args, "elf", None))
        if args.command == "probe":
            panel, cpu = widenstudy.COHORTS[args.cohort]
            binary = tmp / "worker"
            widenbench.probe(tmp, binary, panel, cpu)
            observed = clockwork.matches(
                binary, cast.result["symbols"], tuple(cast.bodies)
            )
            if set(observed) != cast.bodies.keys():
                raise ValueError("incomplete widening worker")
            copy_probe(binary, args.output)
        elif args.command == "validate":
            performance = widenstudy.compare(cast, args.cohort, args.samples)
            performance.report(table=args.table)
            return performance.passes()
        elif getattr(args, "json", False):
            print(json.dumps(cast.result, indent=2))
        else:
            cast.report()
        return True
    if getattr(args, "result", None) == "sieve":
        scanner = sieve.certify(tmp, getattr(args, "elf", None))
        if args.command == "probe":
            panel, cpu = sievestudy.COHORTS[args.cohort]
            binary = tmp / "worker"
            sievebench.probe(tmp, binary, panel, cpu)
            clockwork.matches(binary, scanner.result["symbols"], (sievebench.SYMBOL,))
            copy_probe(binary, args.output)
        elif args.command == "validate":
            assessment = sievestudy.compare(scanner, args.cohort, args.samples)
            assessment.report(table=args.table)
            return assessment.passes()
        elif getattr(args, "json", False):
            print(json.dumps(scanner.result, indent=2))
        else:
            scanner.report()
        return True
    if getattr(args, "result", None) == "turn":
        if getattr(args, "cohort", None) == "sonar":
            ping = sonar.worker(tmp)
            if args.command == "probe":
                copy_probe(ping, args.output)
                return True
            signal = sonar.compare(args.samples)
            signal.report(table=args.table)
            return all(r.selects for r in signal.lanes(1))
        rotation = turn.certify(tmp, getattr(args, "elf", None))
        rotation.replay()
        if args.command in {"probe", "validate"}:
            experiment = turnbench.panel(tmp, rotation)
            rotor = experiment.worker(tmp)
            if args.command == "probe":
                copy_probe(rotor, args.output)
                return True
            comparison = turnstudy.compare(rotation, experiment, args.samples)
            comparison.report(table=args.table)
            return comparison.passes()
        if getattr(args, "json", False):
            print(json.dumps(rotation.result, indent=2))
        else:
            rotation.report()
        return True
    if getattr(args, "result", None) == "hedge":
        pair = hedge.certify(tmp, getattr(args, "elf", None))
        pair.replay()
        if args.command == "probe":
            copy_probe(pair.worker(tmp), args.output)
        elif args.command == "validate":
            group = hedgestudy.compare(pair, args.samples)
            group.report(table=args.table)
            return group.passes()
        elif getattr(args, "json", False):
            print(json.dumps(pair.result, indent=2))
        else:
            pair.report()
        return True
    if getattr(args, "result", None) == "fold":
        return words(tmp, args)
    if getattr(args, "result", None) == "xor4096":
        return wide(tmp, args)
    if getattr(args, "result", None) == "xor256":
        return bitmap(tmp, args)
    if getattr(args, "scope", None) == "function":
        calls.certify(
            tmp,
            args.target,
            getattr(args, "elf", None),
            as_json=getattr(args, "json", False),
        )
        return True
    if getattr(args, "target", None) in nv.CORES:
        return neoverse(tmp, args)
    if args.command in {"bounds", "certify"}:
        path = args.elf.absolute() if getattr(args, "elf", None) else assemble(tmp)
        seal = certify(tmp, Image.read(path))
        if getattr(args, "json", False):
            print(json.dumps(seal.receipt(), indent=2))
        else:
            report(seal)
        return True
    cases = validate.baseline()
    if args.command == "calibrate":
        validate.calibrate(tmp, cases, args.model)
        return True
    exe = assemble(tmp, list(cases))
    image = Image.read(exe)
    axes = validate.replay(tmp, image, cases)
    if args.command == "distinguish":
        diagnose(tmp, image, cases, axes)
        return True
    proof = certify(tmp, image)
    if proof.prices != cases["rebuild"].predicted:
        raise ValueError("linked profile differs from certificate")
    if args.command == "validate":
        return not validate.evaluate(
            cases, args.model, new=args.samples, table=args.table
        )
    report(proof)
    if proof.receipt() != json.loads((EVIDENCE / "raid5.json").read_text()):
        raise ValueError("receipt does not match evidence/raid5.json")
    if args.command == "check":
        prep.replay(tmp)
        utf8proof.certify(tmp)
        utf8study.compare(tmp)
        if not islands.score():
            raise ValueError("UTF-8 re-entry fails the Arrow gate")
        mixture.audit(tmp)
        if reflux.score():
            raise ValueError("expected the multi-front reader counterexample")
        if not utf8study.relay_score():
            raise ValueError("UTF-8 lead selection disagrees with frozen sweeps")
        paced = salvo.certify(tmp)
        paced.replay()
        versions = tandem.roster(paced, dense.certify(tmp, 512))
        tandem.worker(tmp, versions)
        tandem.replay(paced, versions).report(table=False)
        product = dense.certify(tmp)
        factory.emit(
            tmp,
            factory.Recipe("andnot", dense.MAX_BYTES, factory.index(factory.COLUMNS)),
            tmp / "Proof.S",
        )
        masks_checked = census.run(tmp, product)
        if masks_checked != {
            "total": 3160,
            "valid": 158,
            "accepted": 158,
            "identical": 0,
        }:
            raise ValueError(f"XOR transposition census changed: {masks_checked}")
        print("XOR swaps: 158/3160 valid; independent and Lean checks agree")
        maskbench.worker(tmp, product)
        maskstudy.replay(product).report(table=False)
        selected = hotbench.certify(tmp)
        hotbench.worker(tmp, selected)
        hotstudy.replay(selected).report(table=False)
        for audit in braidstudy.replay(tmp):
            audit.report()
        for run_x86 in indexstudy.replay(lathe.certify(tmp)):
            run_x86.report()
        proof = crucible.certify(tmp)
        portstudy.replay(tmp, proof)
        for host in forgestudy.replay(tmp, proof):
            host.report()
        for trial in headroom.replay(proof):
            trial.report()
        widenstudy.replay(widen.certify(tmp)).report(table=False)
        sievestudy.replay(sieve.certify(tmp)).report(table=False)
        turnstudy.replay(tmp, turn.certify(tmp)).report(table=False)
        sonar.replay(tmp).report(table=False)
        duel = hedge.certify(tmp)
        duel.worker(tmp)
        hedgestudy.replay(duel).report(table=False)
        emitted = cascade.certify(tmp)
        emitted.replay()
        emitted.worker(tmp)
        cascadestudy.replay(emitted).report(table=False)
        folds = fold.certify(tmp)
        wordbench.worker(tmp, folds.bodies)
        wordstudy.replay(folds).report(table=False)
        surface.replay(surface.certify(tmp))
        cycles.replay(clockwork.certify(tmp))
        recency.replay(tmp)
        graviton.check(tmp)
        calls.replay(tmp, image)
        run([sys.executable, ROOT / "tools/legacy.py"], check=True)
        run([sys.executable, ROOT / "tools/press.py", tmp / "site"], check=True)
        check_axioms(lean(ROOT / "site/Prep.lean").splitlines(), ("Prep.margin",))
        lean(ROOT / "tools/Historical.lean")
        check_laws(tmp)
        if diagnose(tmp, image, cases, axes) != (EVIDENCE / "ranking.tsv").read_text():
            raise ValueError("Zen 2 ranking results differ")
        lean(ROOT / "impact/AsciiBound.lean")
        lean(ROOT / "impact/Forecast.lean")
        validate.history(cases)
        if validate.evaluate(cases, Model.V4) != {"returnpass", "quarters", "uneven"}:
            raise ValueError("historical hot-v4 falsification did not reproduce")
    validate.differential(exe)
    print(f"{len(cases)} kernels agree with bytewise XOR", flush=True)
    if args.measure:
        validate.measure(exe, args.measure)
        return not validate.evaluate(cases, Model.V4, new=args.measure)
    print(
        "Proof and evidence replay passed. Accuracy is scored separately by validate."
    )
    return True


if __name__ == "__main__":
    try:
        with TemporaryDirectory() as work:
            passed = main(Path(work))
    except CalledProcessError as error:
        if error.stdout:
            print(error.stdout, file=sys.stderr)
        sys.exit(str(error))
    except (ValueError, OSError) as error:
        sys.exit(str(error))
    sys.exit(0 if passed else 1)
