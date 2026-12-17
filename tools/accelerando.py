"""Certify RAID-5 or audit the Zen 2 clocks."""

import argparse
import json
import sys
from hashlib import sha256
from pathlib import Path
from subprocess import CalledProcessError
from tempfile import TemporaryDirectory

import validate
from distinguish import diagnose
from gate import EVIDENCE, ROOT, TARGET, Seal, assemble, build, certify, lean
from linked import Image
from validate import Model


def arguments() -> argparse.Namespace:
    parser = argparse.ArgumentParser(prog="accelerando", description=__doc__)
    commands = parser.add_subparsers(required=True, dest="command")
    commands.add_parser("list", help="list results")
    check = commands.add_parser(
        "check", help="check proofs, linked bytes, evidence and differential execution"
    )
    check.add_argument("--measure", type=Path, metavar="NEW.tsv")
    for name, description in (
        ("bounds", "replay the certified endpoints"),
        ("certify", "check a linked region and its axioms"),
        ("distinguish", "exhibit incompatible observations in a feature class"),
        ("validate", "score recorded or new measurements"),
        ("calibrate", "sweep a clock parameter on its fit set"),
        ("measure", "measure on a Slurm timing worker"),
    ):
        cmd = commands.add_parser(name, help=description)
        cmd.add_argument("result", choices=["raid5"])
        if name == "certify":
            cmd.add_argument("--elf", type=Path, help="unstripped object or executable")
            cmd.add_argument("--json", action="store_true")
        elif name == "validate":
            cmd.add_argument(
                "--model", type=Model, choices=list(Model), default=Model.V4
            )
            cmd.add_argument("--samples", type=Path)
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
    return parser.parse_args()


def report(seal: Seal) -> None:
    p = seal.prices
    print(f"raid5  {len(seal.region)} bytes  SHA-256 {sha256(seal.region).hexdigest()}")
    print("Accelerando.Raid5.Eligible: adaptive reads; full x86 refinement assumed")
    for i, (cost, span) in enumerate(p.clocks, 1):
        print(
            f"{TARGET}/hot-v{i}  lower = upper = {cost} cycles  (read floor {cost}, write floor {seal.write_floors[i - 1]}, span {span})"
        )


def main(tmp: Path) -> bool:
    args = arguments()
    if args.command == "list":
        print(
            f"raid5  {TARGET}/hot-v1, hot-v2, hot-v3, hot-v4  kernels/raid5/rebuild.S"
        )
        return True
    targets = ("Historical",) if args.command == "check" else ()
    build(*targets)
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
    if args.command == "distinguish":
        validate.identify(image, cases)
        diagnose(tmp, image, cases)
        return True
    proof = certify(tmp, image)
    validate.replay(tmp, image, cases)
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
        lean(ROOT / "tools/Historical.lean")
        diagnose(tmp, image, cases)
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
    print("Proof and evidence replay passed. The 1.2× accuracy target failed.")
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
