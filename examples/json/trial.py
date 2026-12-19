"""Verify the pinned serializers, run on Slurm or package for an isolated CPU."""

import argparse
import json
import os
import sys
from hashlib import sha256
from pathlib import Path
from shutil import copy, copyfile, which
from subprocess import check_output, run
from tempfile import TemporaryDirectory

from prepare import ARCHIVE, ROOT, buffer, integrate, unpack

sys.path.insert(0, str(ROOT / "tools"))
from linked import Image

HERE = Path(__file__).resolve().parent
LANES = Path.home() / ".local/libexec/cpu-lanes"
BULK = [LANES] if LANES.is_file() else []
BENCH = "17b13dd2d7a5e5fdd5594e847077932f955b5e2b"
PULL = "3aaac19d42b4cc4ad6cf796bcad00a7139cfcf5c"
FILES = {
    "twitter.json": "a08b769f32b95f426cbc3abafcec65c1a19d3eb544d4ddf320eae142c99efc5d",
    "citm_catalog.json": "a73e7a883f6ea8de113dff59702975e60119b4b58d451d518a929f31c92e2059",
    "canada.json": "f83b3b354030d5dd58740c68ac4fecef64cb730a0d12a90362a7f23077f50d78",
    "portable.rs": "ed8a1354479422c214732f6b9060132bc09caa276ba75964c1d0c005a98f567c",
}
BUILDS = {"generic": "", "v3": "-Ctarget-cpu=x86-64-v3"}


def fixtures(folder: Path | None, work: Path) -> None:
    for name, digest in FILES.items():
        if folder is not None:
            data = (folder / name).read_bytes()
        else:
            path = (
                f"json/contents/src/ser.rs?ref={PULL}"
                if name == "portable.rs"
                else f"json-benchmark/contents/data/{name}?ref={BENCH}"
            )
            data = check_output(
                [
                    "gh",
                    "api",
                    f"repos/serde-rs/{path}",
                    "-H",
                    "Accept: application/vnd.github.raw+json",
                ]
            )
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"wrong fixture: {name}")
        (work / name).write_bytes(data)


def arms(work: Path) -> None:
    for arm in ("portable", "sink", "candidate"):
        dest = work / arm
        unpack(ARCHIVE, dest)
        manifest = dest / "Cargo.toml"
        manifest.write_text(
            manifest.read_text().replace(
                'name = "serde_json"', f'name = "serde_json_{arm}"', 1
            )
        )
        if arm == "portable":
            copyfile(work / "portable.rs", dest / "src/ser.rs")
        else:
            if arm == "candidate":
                integrate(dest)
            buffer(dest)


def binary(exe: Path, reference: Image) -> tuple[str, int]:
    image = Image.read(exe)
    name = "accelerando_json_prefix"
    if image.function(name) != reference.function(name):
        raise ValueError(f"{exe}: scanner differs from scan.S")
    code, sites = image.inline("json")
    if code != reference.inline("json")[0]:
        raise ValueError(f"{exe}: inline scan differs from short.S")
    return sha256(exe.read_bytes()).hexdigest(), sites


def trial(
    work: Path,
    target: Path,
    out: Path | None,
    pack: Path | None,
    reference: Image,
    offline: bool,
) -> dict:
    arms(work)
    if not offline:
        run(["cargo", "fetch", "--locked"], cwd=work, check=True)
    builds = {}
    for name, flags in BUILDS.items():
        dest = target / name
        env = dict(os.environ, RUSTFLAGS=flags, CARGO_TARGET_DIR=dest)
        env.pop("CARGO_ENCODED_RUSTFLAGS", None)
        run(
            ["cargo", "build", "--offline", "--locked", "--release"],
            cwd=work,
            env=env,
            check=True,
        )
        check, race = (dest / "release" / b for b in ("verify", "race"))
        race_hash, measured = binary(race, reference)
        check_hash, checked = binary(check, reference)
        builds[name] = {
            "rustflags": flags,
            "race": race_hash,
            "verify": check_hash,
            "sites": {"race": measured, "verify": checked},
        }
        run([*BULK, check], cwd=work, check=True)
        print(name, builds[name], flush=True)
        if pack is not None:
            for program in check, race:
                copy(program, pack / f"primary-{name}-{program.name}")
        if out is not None:
            for k in range(3):
                label = f"{name}-{k + 1}"
                samples = check_output(
                    [
                        "srun",
                        "--partition=timing",
                        "--exact",
                        "--ntasks=1",
                        "--cpus-per-task=1",
                        "--cpu-bind=threads",
                        "--mem=1024M",
                        "--time=00:04:00",
                        "-J",
                        "json-escape",
                        race,
                    ],
                    cwd=work,
                )
                (out / f"{label}.tsv").write_bytes(samples)
    return builds


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--inputs", type=Path, help="use cached fixtures instead of GitHub"
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--measure", type=Path, metavar="NEW_DIR")
    mode.add_argument("--pack", type=Path, metavar="NEW_DIR")
    args = parser.parse_args()
    wrapper = Path.home() / "bin/cargo"
    if wrapper.exists() and which("cargo") != str(wrapper):
        raise RuntimeError(f"expected {wrapper} on PATH")
    scratch = Path("/data/main/cargo-target")
    out = args.measure
    destination = out or args.pack
    if destination is not None:
        destination.mkdir()
    with (
        TemporaryDirectory() as temp,
        TemporaryDirectory(dir=scratch if scratch.is_dir() else None) as arena,
    ):
        root = Path(temp)
        fixtures(args.inputs, root)
        guard = root / "guard"
        run(
            [
                *BULK,
                "gcc",
                "-O2",
                "-I",
                ROOT / "kernels/json",
                HERE / "guard.c",
                HERE / "guard.S",
                ROOT / "kernels/json/scan.S",
                "-o",
                guard,
            ],
            check=True,
        )
        reference = Image.read(guard)
        if args.pack is not None:
            for filename in FILES:
                if filename.endswith(".json"):
                    copyfile(root / filename, args.pack / filename)
            copy(HERE / "measure", args.pack / "measure")
            copy(guard, args.pack / "guard")
        else:
            run([*BULK, guard, *(["--require"] if out else [])], check=True)
        record: dict[str, object] = {
            "rustc": check_output(["rustc", "-V"], text=True).strip(),
            "symbol": sha256(reference.function("accelerando_json_prefix")).hexdigest(),
            "inline": sha256(reference.inline("json")[0]).hexdigest(),
        }
        for src in ("Trial.toml", "Cargo.lock", "race.rs", "verify.rs"):
            copyfile(HERE / src, root / ("Cargo.toml" if src == "Trial.toml" else src))
        record["primary"] = trial(
            root, Path(arena), out, args.pack, reference, args.inputs is not None
        )
        if destination is not None:
            (destination / "builds.json").write_text(
                json.dumps(record, indent=2) + "\n"
            )


if __name__ == "__main__":
    main()
