"""Build the same Linux/AArch64 callback worker as on Graviton5."""

from pathlib import Path
from subprocess import run

from arm import PROBE_FLAGS
from clockwork import digest, executable
from gate import BULK, ROOT

KERNEL = ROOT / "kernels/prep"
PANEL = ROOT / "calibration/prep"
SYMBOL = "accelerando_prep64"
DAV1D = "b546257f770768b2c88258c533da38b91a06f737"  # 1.5.3
# sha256sum of the ordered sha256sum lines. Only these translation
# units and their transitive upstream includes enter the build.
UPSTREAM = (
    "src/arm/64/mc.S",
    "src/arm/64/mc_dotprod.S",
    "src/arm/asm.S",
    "src/arm/64/util.S",
    "src/tables.c",
    "src/tables.h",
    "src/levels.h",
    "include/common/attributes.h",
    "include/common/intops.h",
    "include/dav1d/headers.h",
)
PIN = "226e1e61410ff9a9e32826384e29b7d8fb11225222260c15e270ede86d659088"


def stock(src: Path, out: Path) -> list[Path]:
    manifest = []
    for name in UPSTREAM:
        body = (src / name).read_bytes()
        manifest.append(f"{digest(body)}  {name}\n")
        target = out / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(body)
    if digest("".join(manifest).encode()) != PIN:
        raise ValueError(f"expected dav1d 1.5.3 at {DAV1D}")

    compiler = [
        *BULK,
        "clang",
        "--target=aarch64-linux-gnu",
        "-I.",
        "-I",
        PANEL,
        "-c",
    ]
    for source in UPSTREAM[:2]:
        run(
            [*compiler, "-mcpu=neoverse-v3", "-DBITDEPTH=8", source],
            cwd=out,
            check=True,
        )
    run(
        [*compiler, "-ffreestanding", "-Iinclude", "-O3", "src/tables.c"],
        cwd=out,
        check=True,
    )
    return [out / name for name in ("mc.o", "mc_dotprod.o", "tables.o")]


def assemble(target: Path, *, controls: bool = False) -> bytes:
    run(
        [
            *BULK,
            "clang",
            *PROBE_FLAGS,
            f"-Wl,-e,{SYMBOL}",
            *(["-DPREP_CONTROLS"] if controls else []),
            KERNEL / "prep.S",
            "-o",
            target,
        ],
        check=True,
    )
    return executable(target).function(SYMBOL)


def worker(tmp: Path, dav1d: Path, body: bytes, *, pressure: bool = False) -> Path:
    objects = stock(dav1d, tmp / "dav1d")
    target = tmp / "panel"
    run(
        [
            *BULK,
            "clang",
            *PROBE_FLAGS,
            "-mcpu=neoverse-v3",
            "-DPREP_CONTROLS",
            "-I",
            ROOT / "calibration/schedule",
            "-I",
            KERNEL,
            KERNEL / "prep.S",
            PANEL / "panel.c",
            PANEL / "enemy.S",
            *(["-DPREP_PRESSURE", PANEL / "maul.S"] if pressure else []),
            *objects,
            "-o",
            target,
        ],
        check=True,
    )
    if executable(target).function(SYMBOL) != body:
        raise ValueError("predictor bytes changed in the worker")
    return target


def split(slot: int, reverse: bool) -> int:
    return (0x55, 0xC6)[(slot % 2) ^ reverse]


def teeth(tmp: Path, cross: bool | None = None) -> tuple[Path, list[bytes]]:
    if cross is None:
        names = [SYMBOL, *(f"teeth_{mask}" for mask in range(1, 256))]
        bodies = [f"prep {name}, 2, {i}" for i, name in enumerate(names) if i]
        stem = "teeth"
    else:
        names = [f"site_{i}" for i in range(32)]
        bodies = [
            f"prep {name}, 2, {split(i, cross)}, {4 * (i // 2)}"
            for i, name in enumerate(names)
        ]
        stem = "reverse" if cross else "cross"
    return variants(tmp, stem, names, bodies)


MASKS = (0, 0x55, 0xC6, 0x7F, 0xFF)
CUTS = ("original", "detached", "integer", "stores", "fixed", "before", "add", "after")


def cut(tmp: Path) -> tuple[Path, list[bytes]]:
    names = [f"{form}_{m:02x}" for form in CUTS for m in MASKS]
    bodies = ["#include <cut.S>"]
    bodies.extend(
        f"cut {name}, {i // len(MASKS)}, {MASKS[i % len(MASKS)]}"
        for i, name in enumerate(names)
    )
    for m in MASKS[1:3]:
        names.append(f"anchor_{m:02x}")
        bodies.append(f"prep {names[-1]}, 2, {m}")
    return variants(tmp, "cut", names, bodies)


def variants(
    tmp: Path, stem: str, names: list[str], bodies: list[str]
) -> tuple[Path, list[bytes]]:
    source = tmp / f"{stem}.S"
    source.write_text(
        "\n".join(
            [
                '#include "prep.S"',
                ".text",
                *bodies,
                ".section .rodata",
                ".p2align 3",
                ".global variants",
                "variants:",
                *(f".quad {name}" for name in names),
                "",
            ]
        )
    )
    target = tmp / stem
    run(
        [
            *BULK,
            "clang",
            *PROBE_FLAGS,
            "-mcpu=neoverse-v3",
            *(["-DPREP_CROSS"] if stem in {"cross", "reverse"} else []),
            *(["-DPREP_CUT", "-I", PANEL] if stem == "cut" else []),
            "-I",
            ROOT / "calibration/schedule",
            "-I",
            KERNEL,
            source,
            PANEL / "teeth.c",
            "-o",
            target,
        ],
        check=True,
    )
    image = executable(target)
    return target, [image.function(name) for name in names]
