"""Warm Arrow construction on whole, unmodified line-oriented files."""

import json
import os
from dataclasses import asdict, dataclass
from hashlib import sha256
from pathlib import Path
from statistics import geometric_mean
from subprocess import run

import column
import relay
import rustbench
import utf8proof as proof
import utf8study as study
from gate import BULK

SOURCES = {
    "csv-1.4.0": "52cd9d68cf7efc6ddfaaee42e7288d3a99d613d4b50f76ce9827ae0c6e14f938",
    "time-tz-2.0.0": "733bc522e97980eb421cbf381160ff225bd14262a48a739110f6653c6258d625",
    "rust-stemmers-1.2.0": "e46a2036019fdb888131db7a4c847a1063a7493f971ed94ea82c67eada63ca54",
    "unicode-width-0.2.2": "b4ac048d71ede7ee76d585517add45da530660ef4390e49b098733c6e897f254",
}
FILES = (
    "csv-1.4.0/examples/data/bench/gtfs-mbta-stop-times.csv",
    "csv-1.4.0/examples/data/bench/worldcitiespop.csv",
    *(
        f"time-tz-2.0.0/tz/{k}"
        for k in ("africa", "australasia", "northamerica", "southamerica")
    ),
    *(
        f"rust-stemmers-1.2.0/test_data/voc_{lang}.txt"
        for lang in ("ar", "en", "fi", "it", "pt", "ro")
    ),
    "unicode-width-0.2.2/tests/emoji-test.txt",
)
LOCK = study.DATA / "islands.json"

# Ratios of elapsed time, candidate / control. Require both geometric means
# to clear; reject an individual loss only if it repeats on the same cell.
LIMITS = {"twelve": (0.95, 1.20), "basic": (0.95, 1.10), "stock": (0.90, 1.10)}


@dataclass(frozen=True, slots=True)
class Text:
    size: int
    rows: int
    dirty128: int
    digest: str

    @staticmethod
    def read(path: Path) -> Text:
        data = path.read_bytes()
        data.decode("utf-8")
        return Text(
            len(data),
            data.count(b"\n") + int(not data.endswith(b"\n")),
            sum(not data[j : j + 128].isascii() for j in range(0, len(data), 128)),
            sha256(data).hexdigest(),
        )


def inputs() -> dict[str, object]:
    return {
        "relay": relay.inputs(),
        "sources": SOURCES,
        "inputs": {
            str(p.relative_to(proof.ROOT)): sha256(p.read_bytes()).hexdigest()
            for p in (
                Path(__file__),
                proof.HERE / "rows.rs",
                *sorted(
                    p for p in proof.RELEASE.iterdir() if p.suffix in {".rs", ".S"}
                ),
            )
        },
        "image": proof.ADAPTIVE,
    }


def locked() -> dict[str, Text]:
    saved = json.loads(LOCK.read_text())
    if inputs() != saved["inputs"] or list(saved["corpus"]) != sorted(FILES):
        raise ValueError("changed islands protocol")
    return {Path(path).stem: Text(**saved["corpus"][path]) for path in FILES}


def cells(corpus: dict[str, Text]) -> list[column.Cell]:
    return [
        column.Cell(k, v.size, 1, offset, "reuse")
        for k, v in corpus.items()
        for offset in (0, 13)
    ]


def worker() -> str:
    src = (proof.HERE / "column.rs").read_text()
    head, tail = src[: src.index("fn fill(")], src[src.index("fn create(") :]
    arms = "".join(
        f'    "{k}", array_{k}, {k}_array, {k}_span, {k}::basic::from_utf8;\n'
        for k in relay.EXTRA
    )
    source = "fn source(label: &str) -> &'static [u8] {\n    match label {\n"
    for path in FILES:
        source += f'        "{Path(path).stem}" => include_bytes!("{path}"),\n'
    source += "        _ => unreachable!(),\n    }\n}\n"
    order = """let mut cases = panel.lines().collect::<Vec<_>>();
    if std::env::args().nth(1).as_deref() == Some("reverse") {
        cases.reverse();
    }
    for label in cases {"""
    return (
        head.replace("contenders! {\n", "contenders! {\n" + arms)
        + source
        + (proof.HERE / "rows.rs").read_text()
        + tail.replace("for label in panel.lines() {", order)
    )


def build(tmp: Path, out: Path, code: bytes, *, freeze: bool = False) -> None:
    rustbench.archives(tmp, SOURCES)
    texts = {p: Text.read(tmp / p) for p in FILES}
    corpus = {Path(p).stem: t for p, t in texts.items()}
    if len(corpus) != len(texts) or (not freeze and corpus != locked()):
        raise ValueError("corpus mismatch")
    panel = tmp / "islands.txt"
    panel.write_text("".join(c.row() + "\n" for c in cells(corpus)))
    src = tmp / "islands.rs"
    src.write_text(worker())
    flags = column.libraries(tmp, proof.RELEASE)
    relay.adapters(tmp, flags)
    pad = tmp / "sensor.S"
    pad.write_text(
        column.sensor(
            (proof.CURRENT / "avx2.S").read_text(),
            (proof.CURRENT / "brake.S").read_text(),
            brake=True,
        )
    )
    objects = []
    for path in (pad, proof.HERE / "column.c"):
        obj = tmp / (path.stem + ".o")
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
                path,
                "-o",
                obj,
            ],
            check=True,
        )
        objects.append(f"-Clink-arg={obj}")
    names = (
        proof.RAW,
        "foreign",
        "simdutf8",
        *relay.EXTRA,
        *("array_" + k for k in relay.ARMS),
    )
    run(
        [
            *flags,
            "--edition=2024",
            "-Dwarnings",
            *objects,
            "-lsimdutf",
            *rustbench.links(tmp, names),
            src,
            "-o",
            out,
        ],
        env={**os.environ, "COLUMN_CASES": str(panel)},
        check=True,
    )
    image = proof.linked(out, code)
    if proof.wire(image) != code or any(
        sha256(proof.wire(image, k)).hexdigest() != proof.PITCHES[relay.LEADS[k]]
        for k in relay.EXTRA
    ):
        raise ValueError("incorrect competing images")
    run([*BULK, out, "check"], check=True)
    if freeze:
        sites = {
            k + s: sha256(image.function(k + s)).hexdigest()
            for k in relay.ARMS
            for s in ("_array", "_span")
        }
        manifest = column.freeze(out, sites)
        manifest.update(
            inputs=inputs(),
            cases=sha256(panel.read_bytes()).hexdigest(),
            corpus={path: asdict(t) for path, t in texts.items()},
        )
        with LOCK.open("x") as f:
            f.write(json.dumps(manifest, sort_keys=True, indent=2) + "\n")


def score(path: Path | None = None, *, table: bool = False) -> bool:
    corpus = locked()
    cases = cells(corpus)
    if path:
        prefix, a, b = path.read_text().split("cpu\tfamily\t")
        if prefix:
            raise ValueError("unexpected islands prefix")
    else:
        a, b = study.frozen("islanda"), study.frozen("islandb")
    sweeps = []
    for raw, expected in ((a, cases), (b, list(reversed(cases)))):
        if path:
            raw = "cpu\tfamily\t" + raw
        sweep = study.column_trials(raw, cases, relay.ARMS)
        if [cell for cell, kind in sweep if kind == "array"] != expected:
            raise ValueError("incorrect sweep order")
        for row in raw.splitlines()[1:]:
            fields = row.split("\t")
            if int(fields[6]) != corpus[fields[1]].rows or int(fields[7]) != 0:
                raise ValueError("changed row layout or page backing")
        sweeps.append(sweep)
    print(
        "Arrow · candidate / control time · geometric means by sweep · worst repeated cell"
    )
    passed = True
    for task in ("array", "span"):
        for arm in relay.ARMS:
            if arm == "auto":
                continue
            ratios = [[s[c, task].ratio("auto", arm) for c in cases] for s in sweeps]
            means = list(map(geometric_mean, ratios))
            repeated = [min(x, y) for x, y in zip(*ratios, strict=True)]
            worst = max(repeated)
            cell = cases[repeated.index(worst)]
            print(
                f"  {task:5} {arm:7} {means[0]:.4f} {means[1]:.4f} · {worst:.4f} {cell.family}+{cell.offset}"
            )
            if task == "array" and arm in LIMITS:
                gm, limit = LIMITS[arm]
                passed &= max(means) <= gm and worst <= limit
    if table:
        print("file offset bytes rows dirty128 old(a,b) basic(a,b) stock(a,b)")
        for c in cases:
            t = corpus[c.family]
            print(
                c.family,
                c.offset,
                t.size,
                t.rows,
                t.dirty128,
                *(
                    f"{s[c, 'array'].ratio('auto', k):.4f}"
                    for k in LIMITS
                    for s in sweeps
                ),
            )
    return passed
