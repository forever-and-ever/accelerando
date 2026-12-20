"""Link one static Rust executable with six real prost string decoders."""

import json
from dataclasses import dataclass
from functools import partial
from hashlib import sha256
from pathlib import Path

import rustbench
from gate import EVIDENCE, ROOT
from linked import Image
from rustbench import CPUS

DATA = EVIDENCE / "sieve"
HERE = ROOT / "calibration/sieve"
LIB = ROOT / "crates/sieve/src"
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
    rustbench.archives(tmp, ARCHIVES)
    flags = rustbench.options(tmp, CPUS[tuned])
    rustlib = partial(rustbench.library, flags, tmp)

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
    obj = rustbench.compile_c(tmp, HERE / "counter.c", "meter")
    data = tmp / "cases.txt"
    data.write_text("".join(c.row() for c in cases))
    names = (
        "accelerando_sieve",
        "control",
        "simdutf8",
        *(f"prost_{tag}" for tag in VALIDATORS),
    )
    rustbench.link(
        tmp, flags, HERE / "worker.rs", output, (obj,), names, SIEVE_CASES=str(data)
    )
    return inspect(output)


def inspect(output: Path) -> dict[str, str]:
    image = Image.read(output, machine=183)
    expected = {"bare", "public", "sieve_read", "sieve_merge", "sieve_decode"}
    for arms in ARMS.values():
        for arm in arms:
            if rustbench.sites(image, arm, SYMBOL) != int(arm in expected):
                raise ValueError(f"{arm}: unexpected direct calls to {SYMBOL}")
    return {
        name: sha256(image.function(name)).hexdigest()
        for name in (SYMBOL, *(s for labels in ARMS.values() for s in labels))
    }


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
