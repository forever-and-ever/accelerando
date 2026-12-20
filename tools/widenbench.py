"""Production widening pairs, twin store paths and a Latin-1 caller."""

import json
from dataclasses import dataclass
from functools import partial
from pathlib import Path
from subprocess import run

import rustbench as cross
from clockwork import digest, executable
from gate import EVIDENCE, ROOT
from widen import LIB, PAIRS, Pair, twins

DATA = EVIDENCE / "widen"
HERE = ROOT / "calibration/widen"
PINS = {
    "simdutf8-0.1.5": "e3a9fe34e3e7a50316060351f37187a3f546bce95496156754b601a5fa71b76e",
    "encoding_rs-0.8.44": "89253175e704ab869b04f9db224d38630e0211a53841a79181deae0889e169f5",
    "multiversion_no_op-1.0.0": "743fb55ba31b18fb1ecef6bdc9aa2743314978ac084044301a7eee33fb99a20d",
    "cfg-if-1.0.4": "9330f8b2ff13f34540b44e946ef35111825727b38d33286ef986142615121801",
    "scopeguard-1.2.0": "94143f37725109f92c262ed2cf5e59bce7498c01bcc1502d7b9afe439a4e9f49",
}
PANELS = ("twist", "folio")
LATIN = PAIRS[0]
BUFFER = ("encode", "neon", "scalable")
FRESH = ("collect_vec", "encode_vec", "append_vec")


def variants(p: Pair) -> tuple[str, ...]:
    return tuple(
        f"{prefix}_{p.tag}"
        for prefix in ("accelerando", "split", "rust", "clang", "wide")
    )


@dataclass(frozen=True, slots=True)
class Case:
    pair: Pair
    n: int
    before: int = 0
    after: int = 0
    layout: str = "fixed"

    @property
    def size(self) -> int:
        return self.n * self.pair.dest // 8

    @property
    def sectors(self) -> int:
        if self.layout != "fixed":
            raise ValueError("need a fixed shape")
        return (self.after % 16 + self.size + 15) // 16

    @property
    def calls(self) -> int:
        if self.layout == "stream":
            return 2048
        return max(128, min(8192, 2 * (2097152 // self.size)))

    @property
    def name(self) -> str:
        return f"{self.pair.tag}_{self.n}_{self.before}_{self.after}_{self.layout[:2]}"

    def retired(self, *, split: bool) -> int:
        k, r = divmod(self.sectors - 2, 8)
        return (
            27
            + 16 * k
            + 8 * (r // 4)
            + 5 * (r // 2 % 2)
            + 4 * (r % 2)
            + (4 * k + r // 2 if split else 0)
        )

    def arms(self, panel: str) -> tuple[str, ...]:
        main = variants(self.pair)
        if panel == "twist":
            if self.sectors < 26:
                raise ValueError("short twin probe")
            return main
        if panel != "folio" or self.pair != LATIN:
            raise ValueError("invalid caller panel")
        if self.layout == "many" or (self.layout == "fixed" and self.sectors < 26):
            main = main[2:]
        return main + BUFFER + FRESH


def cases(panel: str) -> tuple[Case, ...]:
    items = []
    if panel == "twist":
        for p in PAIRS:
            s, t = p.source // 8, p.dest // 8
            n = 8192 // t
            # All source and destination residues modulo 16 for the element type.
            for i in range(16):
                items.append(Case(p, n, 13 * i * s % 64, 5 * i * t % 64))
            for i, delta in enumerate((-63, -15, 7, 51)):
                items.append(Case(p, n + delta, (7 + i) * s, (1 + 2 * i) * t))
            for size in (400, 2048, 4096, 16384):
                items.append(Case(p, size // t + int(size == 400)))
    elif panel == "folio":
        items.extend(Case(LATIN, 4096, i, 2 * (7 * i % 32)) for i in range(64))
        for n in (
            1,
            15,
            32,
            93,
            128,
            201,
            255,
            256,
            384,
            512,
            1023,
            1024,
            1025,
            2048,
            3071,
            4095,
            4097,
            8191,
            16384,
            32768,
        ):
            items.append(Case(LATIN, n, 5, 6))
        items.extend(
            Case(LATIN, 4096, layout=kind)
            for kind in ("sorted", "shuffled", "stream", "many")
        )
        items.append(Case(LATIN, 65536))
    else:
        raise ValueError(f"unknown panel {panel}")
    if len({c.name for c in items}) != len(items):
        raise ValueError("duplicate conversion cells")
    return tuple(items)


def matrix(panel: str) -> str:
    functions = {arm: p for p in PAIRS for arm in variants(p)}
    functions.update(dict.fromkeys((*BUFFER, *FRESH), LATIN))
    lines = [
        *(f"extern transform {k};" for k in functions),
        "static const struct kernel kernels[] = {",
    ]
    for fn, p in functions.items():
        if fn not in FRESH:
            lines.append(f"  {{{fn},{p.source // 8},{p.dest // 8},{int(p.signed)}}},")
    lines.extend(("};", "static const struct cell cells[] = {"))
    for c in cases(panel):
        for i, arm in enumerate(c.arms(panel)):
            lines.append(
                f'  {{"{c.name}_{i}", {arm},{c.pair.source // 8},{c.pair.dest // 8},{c.n},{c.before},{c.after},{c.calls},{c.layout}}},'
            )
    return "\n".join((*lines, "};", ""))


def inspect(output: Path, panel: str) -> dict[str, str]:
    binary = executable(output)
    marked = {arm for c in cases(panel) for arm in c.arms(panel)}
    for p in PAIRS:
        link = variants(p)[4]
        if cross.sites(binary, link, p.symbol, tail=True) != 1:
            raise ValueError(f"{link}: expected one direct kernel call")
    if panel == "folio" and not cross.sites(binary, "append_vec", LATIN.symbol):
        helpers = [name for name in binary.sizes if name.endswith("6worker7widened")]
        if (
            len(helpers) != 1
            or cross.sites(binary, "append_vec", helpers[0]) != 1
            or cross.sites(binary, helpers[0], LATIN.symbol) != 1
        ):
            raise ValueError("no call path from vector append to Latin-1 kernel")
        marked.update(helpers)
    return {name: digest(binary.function(name)) for name in sorted(marked | {"burst"})}


def build(tmp: Path, output: Path, panel: str, cpu: str) -> dict[str, str]:
    cross.archives(tmp, PINS)
    flags = cross.options(tmp, cpu)
    library = partial(cross.library, flags, tmp)
    macro = tmp / "libmultiversion_no_op.so"
    # The crate's AArch64 attribute is a pass-through host proc macro.
    run(
        [
            "rustc",
            f"+{cross.RUST}",
            "--edition=2021",
            "--crate-type=proc-macro",
            "--crate-name=multiversion_no_op",
            "--extern=proc_macro",
            f"--remap-path-prefix={tmp}=lab",
            tmp / "multiversion_no_op-1.0.0/src/lib.rs",
            "-o",
            macro,
        ],
        check=True,
    )
    library("cfg_if", tmp / "cfg-if-1.0.4/src/lib.rs", edition=2018, std=False)
    library("scopeguard", tmp / "scopeguard-1.2.0/src/lib.rs", edition=2015, std=False)
    library(
        "simdutf8",
        tmp / "simdutf8-0.1.5/src/lib.rs",
        edition=2018,
        std=False,
        features=("aarch64_neon", "public_imp"),
    )
    library(
        "encoding_rs",
        tmp / "encoding_rs-0.8.44/src/lib.rs",
        "cfg_if",
        "scopeguard",
        "simdutf8",
        edition=2024,
        std=False,
        features=("alloc",),
        extra=("--extern", f"multiversion_no_op={macro}"),
    )
    library("accelerando_widen", LIB / "lib.rs", edition=2024, features=("alloc",))
    (tmp / "matrix.h").write_text(matrix(panel))
    meter = cross.compile_c(tmp, HERE / "meter.c", "meter", "-I", tmp)
    control = cross.compile_c(tmp, HERE / "control.c", "control", "-mcpu=neoverse-v3")
    split = cross.compile_c(tmp, twins(tmp / "split.S"), "split")
    cross.link(
        tmp,
        flags,
        HERE / "worker.rs",
        output,
        (meter, control, split),
        ("encoding_rs", "accelerando_widen"),
    )
    return inspect(output, panel)


def inputs() -> dict[str, str]:
    sources = [
        HERE / "meter.c",
        HERE / "worker.rs",
        HERE / "control.c",
        LIB / "lib.rs",
        LIB / "widen.S",
        ROOT / "calibration/schedule/counters.h",
    ]
    return {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in sources} | PINS


def freeze(panel: str, symbols: dict[str, str], worker: str) -> dict[str, object]:
    return {
        "matrix": digest(matrix(panel).encode()),
        "symbols": symbols,
        "worker": worker,
        "arms": sum(len(c.arms(panel)) for c in cases(panel)),
    }


def probe(tmp: Path, output: Path, panel: str, cpu: str) -> None:
    frozen = json.loads((DATA / "freeze.json").read_text())
    if inputs() != frozen["inputs"]:
        raise ValueError("changed conversion inputs")
    symbols = build(tmp, output, panel, cpu)
    if freeze(panel, symbols, digest(output.read_bytes())) != frozen[panel][cpu]:
        raise ValueError("linked conversion worker differs from measured build")
