"""Rebuild a Rust caller from hash-pinned crate archives in Cargo's cache."""

import os
import tarfile
from hashlib import sha256
from pathlib import Path
from struct import iter_unpack
from subprocess import check_output, run

from gate import BULK, ROOT
from linked import Image

RUST = "1.100.1"
TARGET = "aarch64-unknown-linux-musl"
CPUS = ("generic", "neoverse-v3")
AMD64 = "x86_64-unknown-linux-gnu"
ARCHIVES = {
    "bytes-1.11.1": "1e748733b7cbc798e1434b6ac524f0c1ff2ab456fe201501e6497c8417a4fc33",
    "prost-0.14.4": "528ac67416ff8646872a3c02cad9cc4ee5dc9f9540c9b10771855c95cb2e5ae1",
    "simdutf8-0.1.5": "e3a9fe34e3e7a50316060351f37187a3f546bce95496156754b601a5fa71b76e",
}


def decoder(path: Path, call: str) -> None:
    text = path.read_text()
    orig = "match str::from_utf8(drop_guard.0)"
    use = "use core::str;\n"
    if text.count(orig) != 1 or text.count(use) != 1:
        raise ValueError("prost string merge changed")
    path.write_text(text.replace(orig, f"match {call}(drop_guard.0)").replace(use, ""))


def archives(tmp: Path, sources: dict[str, str]) -> None:
    cargo = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo"))
    for name, expected in sources.items():
        source = next(
            (
                f
                for f in (cargo / "registry/cache").glob(f"*/{name}.crate")
                if sha256(f.read_bytes()).hexdigest() == expected
            ),
            None,
        )
        if source is None:
            package, version = name.rsplit("-", 1)
            raise ValueError(
                f"missing {name}.crate: run cargo info {package}@{version}"
            )
        with tarfile.open(source, "r:gz") as archive:
            for item in archive:
                if not item.isfile() or not item.name.startswith(name + "/"):
                    raise ValueError(f"{name}: unexpected archive member")
                archive.extract(item, tmp, filter="data")


def options(tmp: Path, cpu: str, target: str = TARGET) -> list[str]:
    if cpu not in {TARGET: CPUS, AMD64: ("x86-64",)}[target]:
        raise ValueError(f"unknown target CPU {cpu}")
    rust = ["rustc", f"+{RUST}"]
    identity = check_output([*rust, "--version"], text=True).strip()
    if not identity.startswith(f"rustc {RUST} "):
        raise ValueError(f"expected rustc {RUST}")
    return [
        *rust,
        "--target",
        target,
        "-Copt-level=3",
        "-Cpanic=abort",
        "-Ccodegen-units=1",
        f"-Ctarget-cpu={cpu}",
        f"--remap-path-prefix={tmp}=lab",
        f"--remap-path-prefix={ROOT}=accelerando",
        "-L",
        f"dependency={tmp}",
    ]


def library(
    flags: list[str],
    tmp: Path,
    name: str,
    source: Path,
    *deps: str,
    edition: int = 2021,
    std: bool = True,
    features: tuple[str, ...] = (),
    extra: tuple[str, ...] = (),
) -> None:
    run(
        [
            *flags,
            f"--edition={edition}",
            "--crate-name",
            name,
            "--crate-type=rlib",
            *(["--cfg", 'feature="std"'] if std else []),
            *(arg for feature in features for arg in ("--cfg", f'feature="{feature}"')),
            *links(tmp, deps),
            *extra,
            source,
            "-o",
            tmp / f"lib{name}.rlib",
        ],
        check=True,
    )


def compile_c(tmp: Path, src: Path, name: str, *options: str | Path) -> Path:
    obj = tmp / (name + ".o")
    run(
        [
            *BULK,
            "clang",
            "--target=aarch64-linux-musl",
            "-Wall",
            "-Werror",
            "-Wextra",
            "-O3",
            "-ffreestanding",
            "-fno-builtin",
            "-fno-stack-protector",
            "-I",
            ROOT / "calibration/schedule",
            "-c",
            *options,
            src,
            "-o",
            obj,
        ],
        check=True,
    )
    return obj


def link(
    tmp: Path,
    flags: list[str],
    src: Path,
    output: Path,
    objects: tuple[Path, ...],
    names: tuple[str, ...],
    **env: str,
) -> None:
    run(
        [
            *flags,
            "--edition=2024",
            "-Dwarnings",
            "-Clinker=rust-lld",
            "-Clto=fat",
            *(f"-Clink-arg={obj}" for obj in objects),
            *links(tmp, names),
            src,
            "-o",
            output,
        ],
        check=True,
        env={**os.environ, **env},
    )
    if "INTERP" in check_output(["readelf", "-lW", output], text=True):
        raise ValueError("expected a static worker")


def sites(image: Image, name: str, callee: str, *, tail: bool = False) -> int:
    start = image.symbols[name]
    target = image.symbols[callee]
    return sum(
        (word >> 26 == 0b100101 or (tail and word >> 26 == 0b000101))
        and (word & 0x3FFFFFF) == ((target - start) // 4 - i) % (1 << 26)
        for i, (word,) in enumerate(iter_unpack("<I", image.function(name)))
    )


def links(tmp: Path, names: tuple[str, ...]) -> list[str]:
    return [
        arg
        for name in names
        for arg in ("--extern", f"{name}={tmp / f'lib{name}.rlib'}")
    ]
