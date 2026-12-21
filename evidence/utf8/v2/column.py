"""Compile real Arrow ArrayData constructors differing only at utf8_span."""

import json
import os
from dataclasses import dataclass
from functools import partial
from hashlib import sha256
from pathlib import Path
from subprocess import check_output, run

import escort
import rustbench
from gate import BULK, ROOT
from utf8proof import DUAL, HERE, LIB, RAW, linked

ARROW = "arrow-data-60.2.0"
ARCHIVES = {
    ARROW: "d0a7becabdb9bf3fa058b55845c52e0f792bedc88fd0e28d6580c9730a902b60",
    "simdutf8-0.1.5": rustbench.ARCHIVES["simdutf8-0.1.5"],
}
CALLS = {
    "stock": "std::str::from_utf8",
    "basic": "simdutf8::basic::from_utf8",
    "compat": "simdutf8::compat::from_utf8",
    "cpp": "foreign::cpp",
    "single": "foreign::single",
    "auto": "accelerando_utf8::basic::from_utf8",
    "dense": "accelerando_utf8::basic::from_utf8_dense",
}
DIRECT = ("arrow_buffer", "arrow_schema", "num_integer", "num_traits", "half")


def dependencies(root: Path) -> tuple[list[str], list[str]]:
    result = check_output(
        [
            "cargo",
            f"+{rustbench.RUST}",
            "build",
            "--frozen",
            "--lib",
            "--release",
            "--manifest-path",
            root / "Cargo.toml",
            "--message-format=json-render-diagnostics",
        ],
        text=True,
    )
    artifacts = {}
    for line in result.splitlines():
        event = json.loads(line)
        if (
            event["reason"] == "compiler-artifact"
            and "custom-build" not in event["target"]["kind"]
        ):
            path = Path(event["filenames"][0])
            if path.suffix in (".so", ".rlib"):
                artifacts[event["target"]["name"]] = path
    dirs = sorted({p.parent for p in artifacts.values()})
    return [f"-Ldependency={d}" for d in dirs], [
        arg for name in DIRECT for arg in ("--extern", f"{name}={artifacts[name]}")
    ]


def libraries(tmp: Path) -> list[str]:
    rustbench.archives(tmp, ARCHIVES)
    root = tmp / ARROW
    paths, external = dependencies(root)
    flags = [*rustbench.options(tmp, "x86-64", rustbench.AMD64), *paths]
    lib = partial(rustbench.library, flags, tmp)
    lib("simdutf8", tmp / "simdutf8-0.1.5/src/lib.rs", edition=2018)
    lib(RAW, LIB / "lib.rs", edition=2024)
    lib("foreign", HERE / "foreign.rs", edition=2024)
    data = root / "src/data.rs"
    source = data.read_text()
    needle = "std::str::from_utf8(values.get(first..last)?).ok()?"
    if source.count(needle) != 1:
        raise ValueError("Arrow span check changed")
    try:
        for name, call in CALLS.items():
            data.write_text(
                source.replace(needle, needle.replace(CALLS["stock"], call))
            )
            extra = [] if name == "stock" else [call.split("::")[0]]
            lib(
                f"array_{name}",
                root / "src/lib.rs",
                *extra,
                edition=2024,
                std=False,
                extra=tuple(external),
            )
    finally:
        data.write_text(source)
    return [*flags, *external]


MIB = 1 << 20
TEXT = ("ascii", "mixed", "multi")
READERS = ("pad", "pad2", "four")
SIZES = (48 * MIB + 1536, 112 * MIB + 3584, 152 * MIB + 7168)


@dataclass(frozen=True, slots=True)
class Cell:
    family: str
    size: int
    width: int
    offset: int
    pages: str

    @property
    def streaming(self) -> bool:
        return self.pages != "reuse" and self.offset == 0 and self.family in TEXT

    def row(self) -> str:
        return f"{self.family} {self.size} {self.width} {self.offset} {self.pages}"


def cases() -> list[Cell]:
    return [
        *(
            Cell(family, n, 96, 0, "reuse")
            for n in (32768, 65536, 256 << 10, MIB, 4 * MIB, 16 * MIB)
            for family in TEXT
        ),
        *(
            Cell("mixed", n, width, 5, "reuse")
            for n in (65537, MIB + 31)
            for width in (20, 96, 1024)
        ),
        *(
            Cell(family, n, 96, 5, "reuse")
            for n in (65536, 4 * MIB)
            for family in ("early", "late")
        ),
        *(
            Cell(family, n, 96, 0, pages)
            for n in SIZES
            for pages in ("ordinary", "huge")
            for family in TEXT
        ),
        *(
            Cell("mixed", SIZES[0] + 41, width, 5, "ordinary")
            for width in (20, 96, 1024)
        ),
        *(Cell(family, SIZES[0], 96, 0, "ordinary") for family in ("early", "late")),
    ]


def panel() -> str:
    return "".join(c.row() + "\n" for c in cases())


def inputs() -> dict[str, str]:
    return {
        str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest()
        for p in (
            HERE / "column.c",
            HERE / "column.rs",
            HERE / "foreign.rs",
            HERE / "counter.c",
            HERE / "meter.h",
            Path(__file__),
            ROOT / "tools/rustbench.py",
            ROOT / "tools/escort.py",
            *sorted(LIB.glob("*.rs")),
            LIB / "dual.S",
            LIB / "avx2.S",
        )
    }


def link(tmp: Path, out: Path, code: bytes, flags: list[str]) -> dict[str, str]:
    cases_file = tmp / "columns.txt"
    cases_file.write_text(panel())
    control = tmp / "pad_column.S"
    control.write_text(
        escort.reduce(
            ".intel_syntax noprefix\n"
            + escort.tide.BASE.read_text()
            + escort.tide.EXT.read_text(),
            "pad_one",
            "nop",
        )
    )
    objects = []
    for source in (control, HERE / "column.c"):
        obj = tmp / (source.stem + ".o")
        run(
            [
                *BULK,
                "gcc",
                "-O3",
                "-mavx2",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-c",
                source,
                "-o",
                obj,
            ],
            check=True,
        )
        objects.append(f"-Clink-arg={obj}")
    names = (RAW, "foreign", "simdutf8", *(f"array_{name}" for name in CALLS))
    run(
        [
            *flags,
            "--edition=2024",
            "-Dwarnings",
            *objects,
            "-lsimdutf",
            *rustbench.links(tmp, names),
            HERE / "column.rs",
            "-o",
            out,
        ],
        env={**os.environ, "COLUMN_CASES": str(cases_file)},
        check=True,
    )
    image = linked(out, code)
    image.function(DUAL)
    for name in (RAW, DUAL):
        if escort.accesses(out, name) != escort.accesses(
            out, name.replace(RAW, "pad_one")
        ):
            raise ValueError("linked matched reader differs")
    return {
        arm: sha256(image.function(arm)).hexdigest()
        for name in CALLS
        for arm in (name + "_array", name + "_span")
    }


def build(tmp: Path, out: Path, code: bytes) -> dict[str, str]:
    return link(tmp, out, code, libraries(tmp))


def freeze(out: Path, sites: dict[str, str]) -> dict[str, object]:
    return {
        "inputs": inputs(),
        "libraries": ARCHIVES,
        "cases": sha256(panel().encode()).hexdigest(),
        "callers": sites,
        "binary": sha256(out.read_bytes()).hexdigest(),
        "rustc": check_output(
            ["rustc", f"+{rustbench.RUST}", "--version"], text=True
        ).strip(),
        "simdutf": check_output(
            ["pkg-config", "--modversion", "simdutf"], text=True
        ).strip(),
    }
