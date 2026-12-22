"""Link default-target Rust UTF-8 readers and prost callers in one image."""

import os
from dataclasses import dataclass
from functools import partial
from hashlib import sha256
from pathlib import Path
from subprocess import check_output, run

import rustbench
from gate import BULK, ROOT
from utf8proof import HERE, LIB, RAW, linked

CALLS = {
    "std": "str::from_utf8",
    "basic": "simdutf8::basic::from_utf8",
    "compat": "simdutf8::compat::from_utf8",
    "auto": "accelerando_utf8::basic::from_utf8",
    "detail": "accelerando_utf8::from_utf8",
}
READ = (*CALLS, "raw", "guard", "cpp", "dense")
PLAIN = ("ascii", "mixed", "dense")
MIB = 1 << 20


@dataclass(frozen=True, slots=True)
class Case:
    task: str
    family: str
    n: int
    offset: int = 0
    pages: str = "reuse"

    @property
    def arms(self) -> tuple[str, ...]:
        return READ if self.task == "read" else tuple(CALLS)

    def row(self) -> str:
        return f"{self.task} {self.family} {self.n} {self.offset} {self.pages}\n"


def cases() -> list[Case]:
    short = (16, 31, 32, 35, 48, 64, 95, 127, 128, 257, 511, 512, 768)
    messages = (16, 64, 127, 256, 1024, 4096, 16384)
    return [
        *(
            Case("read", family, n)
            for n in (*short, 1024, 4096, 8192, 16384, 20480, 65536)
            for family in PLAIN
        ),
        *(
            Case("read", family, n, offset)
            for n in (63, 511, 4096, 16384)
            for family in PLAIN
            for offset in (1, 31, 61)
        ),
        *(
            Case(task, family, n, 5)
            for task in ("merge", "decode")
            for n in messages
            for family in PLAIN
        ),
        *(
            Case(task, family, n, 5)
            for task in ("read", "merge", "decode")
            for n in (64, 4096, 16384)
            for family in ("early", "late")
        ),
        *(Case(task, "varied", 0, 5) for task in ("read", "merge", "decode")),
        *(
            Case("read", family, 128 * MIB, pages=pages)
            for pages in ("huge", "ordinary")
            for family in PLAIN
        ),
    ]


def panel() -> str:
    return "".join(case.row() for case in cases())


def inputs() -> dict[str, str]:
    return {
        str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest()
        for p in sorted(
            [
                *LIB.glob("*.rs"),
                LIB / "avx2.S",
                HERE / "worker.rs",
                HERE / "counter.c",
                HERE / "meter.h",
                ROOT / "tools/rustbench.py",
                ROOT / "tools/utf8bench.py",
            ]
        )
    }


def build(tmp: Path, output: Path, code: bytes) -> dict[str, str]:
    rustbench.archives(tmp, rustbench.ARCHIVES)
    flags = rustbench.options(tmp, "x86-64", rustbench.AMD64)
    lib = partial(rustbench.library, flags, tmp)
    lib("bytes", tmp / "bytes-1.11.1/src/lib.rs", std=False)
    lib("simdutf8", tmp / "simdutf8-0.1.5/src/lib.rs", edition=2018)
    lib(RAW, LIB / "lib.rs", edition=2024)
    src = tmp / "prost-0.14.4/src"
    path = src / "encoding.rs"
    stock = path.read_bytes()
    for tag, call in CALLS.items():
        path.write_bytes(stock)
        deps = ["bytes"]
        if tag != "std":
            rustbench.decoder(path, call)
            deps.append(call.split(":")[0])
        lib(f"prost_{tag}", src / "lib.rs", *deps)
    data = tmp / "cases.txt"
    data.write_text(panel())
    obj = tmp / "counter.o"
    run(
        [
            *BULK,
            "cc",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-O3",
            "-c",
            HERE / "counter.c",
            "-o",
            obj,
        ],
        check=True,
    )
    names = (RAW, "simdutf8", *(f"prost_{tag}" for tag in CALLS))
    run(
        [
            *flags,
            "--edition=2024",
            "-Dwarnings",
            "-Clto=fat",
            f"-Clink-arg={obj}",
            "-lsimdutf",
            *rustbench.links(tmp, names),
            HERE / "worker.rs",
            "-o",
            output,
        ],
        env={**os.environ, "UTF8_CASES": str(data)},
        check=True,
    )
    image = linked(output, code)
    return {
        f"{arm}_{task}": sha256(image.function(f"{arm}_{task}")).hexdigest()
        for task in ("read", "merge", "decode")
        for arm in Case(task, "", 0).arms
    }


def freeze(worker: Path, symbols: dict[str, str]) -> dict[str, object]:
    return {
        "inputs": inputs(),
        "cases": sha256(panel().encode()).hexdigest(),
        "libraries": rustbench.ARCHIVES,
        "binary": sha256(worker.read_bytes()).hexdigest(),
        "callers": symbols,
        "rustc": check_output(
            ["rustc", f"+{rustbench.RUST}", "--version"], text=True
        ).strip(),
        "simdutf": check_output(
            ["pkg-config", "--modversion", "simdutf"], text=True
        ).strip(),
    }
