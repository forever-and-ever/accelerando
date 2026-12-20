"""Link one static Rust executable with six real prost string decoders."""

import json
import os
import tarfile
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
from struct import iter_unpack
from subprocess import check_output, run

from gate import BULK, EVIDENCE, ROOT
from linked import Image

DATA = EVIDENCE / "sieve"
HERE = ROOT / "calibration/sieve"
LIB = ROOT / "crates/sieve/src"
RUST = "1.100.1"
TARGET = "aarch64-unknown-linux-musl"
ARCHIVES = {
    "bytes-1.11.1": "1e748733b7cbc798e1434b6ac524f0c1ff2ab456fe201501e6497c8417a4fc33",
    "prost-0.14.4": "528ac67416ff8646872a3c02cad9cc4ee5dc9f9540c9b10771855c95cb2e5ae1",
    "simdutf8-0.1.5": "e3a9fe34e3e7a50316060351f37187a3f546bce95496156754b601a5fa71b76e",
}
VALIDATORS = {
    "std": "str::from_utf8",
    "pre": "control::filter",
    "same": "control::same",
    "compat": "simdutf8::compat::from_utf8",
    "basic": "simdutf8::basic::from_utf8",
    "sieve": "accelerando_sieve::from_utf8",
}
ARMS = {
    "scan": ("bare", "reference", "public"),
    "read": tuple(f"{tag}_read" for tag in VALIDATORS),
    "merge": tuple(f"{tag}_merge" for tag in VALIDATORS),
    "decode": tuple(f"{tag}_decode" for tag in VALIDATORS),
}
SYMBOL = "accelerando_sieve"
PANELS = {"glass": ("scan", "read"), "letter": ("merge", "decode")}
CPUS = ("generic", "neoverse-v3")


@dataclass(frozen=True, slots=True)
class Case:
    task: str
    size: int
    offset: int = 0
    kind: str = "a"

    @property
    def name(self) -> str:
        return f"{self.task}_{self.size}_{self.offset}_{self.kind}"

    @property
    def calls(self) -> int:
        if not self.size:
            return 512
        return max(128, min(16384, 4194304 // self.size))

    @property
    def sectors(self) -> int:
        if not self.size or self.task != "scan":
            raise ValueError("need a single raw scanner call")
        return (self.size + self.offset % 16 + 15) // 16

    @property
    def retired(self) -> int:
        k, r = divmod(self.sectors - 8, 12)
        # 23 entry, 31 per lap, 5 tests and recovery, two per remaining
        # read, pointer bumps for groups of at least two, 14 final.
        return 42 + 31 * k + 2 * r + (r // 2).bit_count()

    def row(self) -> str:
        return f"{self.name} {self.task} {self.kind} {self.size} {self.offset} {self.calls}\n"


def cases(panel: str) -> tuple[Case, ...]:
    cells = []
    for task in PANELS[panel]:
        cells.extend(Case(task, 4096, i) for i in range(64))
        for size in (0, 32, 127, 512, 2815, 2816, 3073, 8191, 16384, 32768, 131072):
            if task != "scan" or size >= 2816:
                cells.append(Case(task, size, 11 if size else 0))
        for n in (4096, 16384):
            for kind in ("dense", "first", "mid", "last", "bad"):
                if kind != "bad" or panel == "glass":
                    cells.append(Case(task, n, 5, kind))
    if panel == "glass":
        cells.extend(Case("scan", 2816 + 16 * r) for r in range(12))
    return tuple(cells)


def archives(tmp: Path) -> None:
    cargo = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo"))
    for name, expected in ARCHIVES.items():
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


def decoder(path: Path, call: str) -> None:
    text = path.read_text()
    orig = "match str::from_utf8(drop_guard.0)"
    use = "use core::str;\n"
    if text.count(orig) != 1 or text.count(use) != 1:
        raise ValueError("prost string merge changed")
    path.write_text(text.replace(orig, f"match {call}(drop_guard.0)").replace(use, ""))


def build(
    tmp: Path, output: Path, cases: tuple[Case, ...], *, tuned: bool
) -> dict[str, str]:
    if not cases or len(set(cases)) != len(cases):
        raise ValueError("need distinct Sieve cells")
    archives(tmp)
    cpu = "neoverse-v3" if tuned else "generic"
    rust = ["rustc", f"+{RUST}"]
    identity = check_output([*rust, "--version"], text=True).strip()
    if not identity.startswith(f"rustc {RUST} "):
        raise ValueError(f"expected rustc {RUST}")
    flags = [
        *rust,
        "--target",
        TARGET,
        "-Copt-level=3",
        "-Cpanic=abort",
        "-Ccodegen-units=1",
        f"-Ctarget-cpu={cpu}",
        f"--remap-path-prefix={tmp}=lab",
        f"--remap-path-prefix={ROOT}=accelerando",
        "-L",
        f"dependency={tmp}",
    ]

    def rustlib(
        name: str, source: Path, *deps: str, edition: int = 2021, std: bool = True
    ) -> None:
        run(
            [
                *flags,
                f"--edition={edition}",
                "--crate-name",
                name,
                "--crate-type=rlib",
                *(["--cfg", 'feature="std"'] if std else []),
                *links(tmp, deps),
                source,
                "-o",
                tmp / f"lib{name}.rlib",
            ],
            check=True,
        )

    rustlib("bytes", tmp / "bytes-1.11.1/src/lib.rs", std=False)
    rustlib("simdutf8", tmp / "simdutf8-0.1.5/src/lib.rs", edition=2018)
    rustlib("accelerando_sieve", LIB / "lib.rs", edition=2024)
    rustlib("control", HERE / "control.rs", edition=2024)
    base = tmp / "prost-0.14.4/src"
    path = base / "encoding.rs"
    stock = path.read_bytes()
    for tag, call in VALIDATORS.items():
        path.write_bytes(stock)
        if tag != "std":
            decoder(path, call)
        rustlib(
            f"prost_{tag}",
            base / "lib.rs",
            "bytes",
            *(() if tag == "std" else (call.split(":")[0],)),
        )
    obj = tmp / "meter.o"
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
            HERE / "counter.c",
            "-o",
            obj,
        ],
        check=True,
    )
    data = tmp / "cases.txt"
    data.write_text("".join(c.row() for c in cases))
    names = (
        "accelerando_sieve",
        "control",
        "simdutf8",
        *(f"prost_{tag}" for tag in VALIDATORS),
    )
    run(
        [
            *flags,
            "--edition=2024",
            "-Dwarnings",
            "-Clinker=rust-lld",
            "-Clto=fat",
            f"-Clink-arg={obj}",
            *links(tmp, names),
            HERE / "worker.rs",
            "-o",
            output,
        ],
        check=True,
        env={**os.environ, "SIEVE_CASES": str(data)},
    )
    if "INTERP" in check_output(["readelf", "-lW", output], text=True):
        raise ValueError("expected a static worker")
    return inspect(output)


def sites(image: Image, name: str) -> int:
    start = image.symbols[name]
    target = image.symbols[SYMBOL]
    return sum(
        word >> 26 == 0b100101
        and (word & 0x3FFFFFF) == ((target - start) // 4 - i) % (1 << 26)
        for i, (word,) in enumerate(iter_unpack("<I", image.function(name)))
    )


def inspect(output: Path) -> dict[str, str]:
    image = Image.read(output, machine=183)
    expected = {"bare", "public", "sieve_read", "sieve_merge", "sieve_decode"}
    for arms in ARMS.values():
        for arm in arms:
            if sites(image, arm) != int(arm in expected):
                raise ValueError(f"{arm}: unexpected direct calls to {SYMBOL}")
    return {
        name: sha256(image.function(name)).hexdigest()
        for name in (SYMBOL, *(s for labels in ARMS.values() for s in labels))
    }


def links(tmp: Path, names: tuple[str, ...]) -> list[str]:
    return [
        arg
        for name in names
        for arg in ("--extern", f"{name}={tmp / f'lib{name}.rlib'}")
    ]


def freeze(panel: str, source: dict[str, str], worker: str) -> dict[str, object]:
    cells = cases(panel)
    return {
        "worker": worker,
        "symbols": source,
        "cases": sha256("".join(c.row() for c in cells).encode()).hexdigest(),
        "arms": sum(len(ARMS[c.task]) for c in cells),
    }


def inputs() -> dict[str, str]:
    return {
        str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest()
        for p in sorted(
            [
                *HERE.glob("*.rs"),
                HERE / "counter.c",
                ROOT / "calibration/schedule/counters.h",
                *LIB.glob("*.rs"),
                LIB / "sieve.S",
            ]
        )
    }


def probe(tmp: Path, output: Path, panel: str, cpu: str) -> None:
    frozen = json.loads((DATA / "freeze.json").read_text())
    if inputs() != frozen["inputs"]:
        raise ValueError("measurement inputs changed")
    symbols = build(tmp, output, cases(panel), tuned=bool(CPUS.index(cpu)))
    record = freeze(panel, symbols, sha256(output.read_bytes()).hexdigest())
    if record != frozen[panel][cpu]:
        raise ValueError("linked worker differs from measured build")
