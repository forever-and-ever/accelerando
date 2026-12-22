"""Link three byte-certified schedules into the same Arrow caller."""

import json
import os
from hashlib import sha256
from pathlib import Path
from subprocess import run

import column
import gears
import rustbench
import utf8proof as proof
from column import MIB, Cell
from gate import BULK

LEADS = {"auto": 28, "sixteen": 16, "twelve": 12}
EXTRA = tuple(name for name in LEADS if name != "auto")
ARMS = (*column.CALLS, *EXTRA)
SIZE = 72 * MIB
CASES = [
    *(Cell(f, n, 96, 0, "reuse") for n in (256 << 10, 4 * MIB) for f in column.TEXT),
    *(
        Cell(f, n, 96, 0, pages)
        for n in (SIZE, SIZE + 3584)
        for pages in ("ordinary", "huge")
        for f in column.TEXT
    ),
    Cell("mixed", SIZE + 41, 96, 5, "ordinary"),
    *(Cell(f, SIZE, 96, 0, "ordinary") for f in ("early", "late")),
]
PANEL = "".join(c.row() + "\n" for c in CASES)


def inputs() -> dict[str, object]:
    return {
        "gear": gears.inputs(),
        "arrow": sha256((gears.DATA / "brake.json").read_bytes()).hexdigest(),
        "cases": sha256(PANEL.encode()).hexdigest(),
        "driver": sha256(Path(__file__).read_bytes()).hexdigest(),
        "source": sha256((proof.HERE / "relay.c").read_bytes()).hexdigest(),
        "images": {k: proof.PITCHES[v] for k, v in LEADS.items()},
    }


def locked() -> None:
    if inputs() != json.loads((gears.DATA / "relay.json").read_text())["plan"]:
        raise ValueError("changed Arrow lead experiment")


def adapters(tmp: Path, flags: list[str]) -> None:
    split = len(flags) - 2 * len(column.DIRECT)
    data = tmp / column.ARROW / "src/data.rs"
    source = data.read_text()
    call = "std::str::from_utf8(values.get(first..last)?).ok()?"
    if source.count(call) != 1 or flags[split] != "--extern":
        raise ValueError("changed Arrow build")
    try:
        for name in EXTRA:
            src = tmp / name / "src"
            src.mkdir(parents=True, exist_ok=True)
            (src.parent / "README.md").write_text("")
            for file in proof.CURRENT.iterdir():
                if file.suffix in (".rs", ".S"):
                    text = file.read_text().replace(proof.RAW, name)
                    if file.name == "brake.S":
                        text = gears.Delay(LEADS[name]).wire(text)
                    (src / file.name).write_text(text)
            rustbench.library(flags[:split], tmp, name, src / "lib.rs", edition=2024)
            entry = call.replace(column.CALLS["stock"], name + "::basic::from_utf8")
            data.write_text(source.replace(call, entry))
            rustbench.library(
                flags[:split],
                tmp,
                "array_" + name,
                data.parent / "lib.rs",
                name,
                edition=2024,
                std=False,
                extra=tuple(flags[split:]),
            )
    finally:
        data.write_text(source)


def link(tmp: Path, out: Path, code: bytes, flags: list[str]) -> dict[str, str]:
    here = proof.HERE
    cases = tmp / "relay.txt"
    cases.write_text(PANEL)
    worker = tmp / "relay.rs"
    extra = "".join(
        f'    "{k}", array_{k}, {k}_array, {k}_span, {k}::basic::from_utf8;\n'
        for k in EXTRA
    )
    worker.write_text(
        (here / "column.rs")
        .read_text()
        .replace("contenders! {\n", "contenders! {\n" + extra)
    )
    # Reuse the frozen launch protocol without its kernel roster or main.
    original = (here / "gears.c").read_text()
    (tmp / "pressure.h").write_text(
        original[: original.index("typedef uint64_t reader")]
        + original[original.index("struct rank {") : original.index("struct sample {")]
    )
    pad = tmp / "pad.S"
    pad.write_text(
        column.sensor(
            (proof.CURRENT / "avx2.S").read_text(),
            (proof.CURRENT / "brake.S").read_text(),
            brake=True,
        )
    )
    objects = []
    for path in (pad, here / "relay.c"):
        obj = tmp / (path.stem + ".o")
        run(
            [
                *BULK,
                "gcc",
                "-mavx2",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-iquote",
                tmp,
                "-iquote",
                here,
                "-c",
                path,
                "-o",
                obj,
            ],
            check=True,
        )
        objects.append(f"-Clink-arg={obj}")
    names = (proof.RAW, "foreign", "simdutf8", *EXTRA, *("array_" + k for k in ARMS))
    run(
        [
            *flags,
            "--edition=2024",
            "-Dwarnings",
            *objects,
            "-lsimdutf",
            *rustbench.links(tmp, names),
            worker,
            "-o",
            out,
        ],
        env={**os.environ, "COLUMN_CASES": str(cases)},
        check=True,
    )
    image = proof.linked(out, code)
    for name, lead in LEADS.items():
        if (
            proof.pitch(proof.wire(image, proof.RAW if name == "auto" else name))
            != lead
        ):
            raise ValueError(f"lead mismatch: {name}")
    run([*BULK, out, "check"], check=True)
    return {
        k + suffix: sha256(image.function(k + suffix)).hexdigest()
        for k in ARMS
        for suffix in ("_array", "_span")
    }


def build(tmp: Path, out: Path, code: bytes) -> dict[str, str]:
    flags = column.libraries(tmp, proof.CURRENT)
    adapters(tmp, flags)
    return link(tmp, out, code, flags)
