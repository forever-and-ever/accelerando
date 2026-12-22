"""Test whether independent sequential supply predicts a bursty consumer."""

import json
import os
from hashlib import sha256
from pathlib import Path
from statistics import geometric_mean, median
from subprocess import check_output, run
from tempfile import TemporaryDirectory

import gauge
import gears
import islands
import rustbench
import utf8proof as proof
import utf8study as study
from gate import BULK, ROOT

READERS = ("linear", "one", "two", "four", "eight", "look")
CHECKS = ("std", "basic", "cpp", "old", "auto")
SIZES = (256 << 10, 4 << 20, 24 << 20)
BURSTS = ("plain", "1", "2", "4", "8", "16")
PANEL = (
    *(f"{n} 0 {k}" for n in SIZES for k in BURSTS),
    "131072 13 page",
    "2097152 0 jitter",
)
LOCK = study.DATA / "reflux.json"
SIMD = "simdutf8-0.1.5"


def inputs():
    files = [
        Path(__file__),
        Path(gauge.__file__),
        gauge.SOURCE,
        proof.HERE / "reflux.rs",
        proof.HERE / "reflux.c",
        proof.HERE / "readers.c",
        islands.LOCK,
    ]
    return {
        "files": {
            str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest() for p in files
        },
        "islands": islands.inputs(),
        "simdutf8": rustbench.ARCHIVES[SIMD],
    }


def locked():
    lock = json.loads(LOCK.read_text())
    if lock["protocol"] != inputs():
        raise ValueError("changed burst protocol")
    return lock


def build(tmp: Path, out: Path, code: bytes, *, freeze: bool = False):
    if not freeze:
        locked()
    flags = rustbench.options(tmp, "x86-64", rustbench.AMD64)
    rustbench.archives(tmp, {SIMD: rustbench.ARCHIVES[SIMD]})
    rustbench.library(flags, tmp, "simdutf8", tmp / SIMD / "src/lib.rs", edition=2018)
    rustbench.library(flags, tmp, proof.RAW, proof.RELEASE / "lib.rs", edition=2024)
    old = tmp / "prior.S"
    lag = gears.Delay(12)
    old.write_text(
        ".intel_syntax noprefix\n"
        + (
            (proof.CURRENT / "avx2.S").read_text()
            + lag.wire((proof.CURRENT / "brake.S").read_text())
        ).replace(proof.RAW, "prior")
    )
    reader = (proof.HERE / "readers.c").read_text()
    (tmp / "scan.inc").write_text(
        "#include <immintrin.h>\n"
        + reader[
            reader.index("static inline __m256i word") : reader.index("#define FULL")
        ]
    )
    panel = tmp / "cases"
    panel.write_text("".join(c + "\n" for c in PANEL))
    objects = []
    for src in (old, proof.HERE / "reflux.c"):
        obj = tmp / (src.stem + ".o")
        run(
            [
                *BULK,
                "gcc",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-mavx2",
                "-iquote",
                tmp,
                "-c",
                src,
                "-o",
                obj,
            ],
            check=True,
        )
        objects.append(f"-Clink-arg={obj}")
    run(
        [
            *flags,
            "--edition=2024",
            "-Dwarnings",
            *objects,
            "-lsimdutf",
            *rustbench.links(tmp, (proof.RAW, "simdutf8")),
            proof.HERE / "reflux.rs",
            "-o",
            out,
        ],
        env={**os.environ, "REFLUX_CASES": str(panel)},
        check=True,
    )
    image = proof.linked(out, code)
    if (
        proof.wire(image) != code
        or sha256(proof.wire(image, "prior")).hexdigest() != proof.PITCHES[12]
    ):
        raise ValueError("unrecognized burst candidate or control")
    if not freeze:
        run([*BULK, out, "check"], check=True)
        return
    with TemporaryDirectory(dir=tmp) as leaf:
        run([*BULK, out, "check", leaf], check=True)
        paths = [Path(leaf) / c.replace(" ", "-") for c in PANEL]
        values = profiles(paths, [int(c.split()[1]) for c in PANEL])
        data = dict(zip(PANEL, values, strict=True))
    rustbench.archives(tmp, islands.SOURCES)
    corpus = profiles([tmp / path for path in islands.FILES], [0] * len(islands.FILES))
    if any(
        v["digest"] != t.digest
        for v, t in zip(corpus, islands.locked().values(), strict=True)
    ):
        raise ValueError("changed file panel")
    result = {
        "protocol": inputs(),
        "binary": sha256(out.read_bytes()).hexdigest(),
        "cases": data,
        "files": dict(zip(islands.FILES, corpus, strict=True)),
        "simdutf": check_output(
            ["pkg-config", "--modversion", "simdutf"], text=True
        ).strip(),
        "rust": check_output(flags[:2] + ["--version"], text=True).strip(),
    }
    with LOCK.open("x") as f:
        f.write(json.dumps(result, sort_keys=True, indent=2) + "\n")


def profiles(files: list[Path], offsets: list[int]):
    panel = gauge.compute(files)

    def stats(f: gauge.Frontier, offset: int):
        limits = []
        for room in (256, 512):
            hit = f.first(offset, room)
            limits.append(None if hit is None else [hit.rate, hit.peak, hit.room])
        return limits

    return [
        {
            "digest": sha256(p.read_bytes()).hexdigest(),
            "lines": f.lines(delta),
            "thresholds": stats(f, delta),
            "at13": stats(f, 13),
        }
        for f, p, delta in zip(panel, files, offsets, strict=True)
    ]


def load(raw: str, reverse: bool):
    header, *rows = raw.splitlines()
    if header.split() != [
        "cpu",
        "bytes",
        "offset",
        "burst",
        "arm",
        "round",
        "calls",
        "cycles",
        "instructions",
        "ns",
    ]:
        raise ValueError("incorrect burst header")
    groups = {}
    cpus = set()
    for row in rows:
        cpu, n, offset, mode, arm, rd, calls, c, i, ns = row.split("\t")
        label = f"{n} {offset} {mode}"
        cpus.add(int(cpu))
        count = int(calls)
        if (
            label not in PANEL
            or arm not in READERS + CHECKS
            or min(int(c), int(i), int(ns)) <= 0
            or count != max(4194304 // int(n), 1)
        ):
            raise ValueError("unexpected burst observation")
        series = groups.setdefault(label, {}).setdefault(arm, {})
        if int(rd) in series:
            raise ValueError("duplicate burst observation")
        series[int(rd)] = study.Reading(int(c), int(i), int(ns))
    if (
        len(cpus) != 1
        or min(cpus) < 0
        or tuple(groups) != (PANEL[::-1] if reverse else PANEL)
    ):
        raise ValueError("burst sweep incomplete or out of order")
    for group in groups.values():
        if group.keys() != set(READERS + CHECKS) or any(
            series.keys() != set(range(15)) for series in group.values()
        ):
            raise ValueError("incomplete burst matrix")
    return groups


def score(path: Path | None = None, *, table: bool = False) -> bool:
    manifest = locked()
    if path:
        prefix, a, b = path.read_text().split("cpu\tbytes\t")
        if prefix:
            raise ValueError("unexpected burst prefix")
        samples = ("cpu\tbytes\t" + a, "cpu\tbytes\t" + b)
    else:
        samples = (study.frozen("refluxa"), study.frozen("refluxb"))
    success = True
    if table:
        print(
            "bytes offset burst sweep min256 min512 sequential best ours ours/seq ours/best vs-basic vs-old vs-cpp vs-std"
        )
    for reverse, raw in enumerate(samples):
        observations = load(raw, bool(reverse))
        forecast = {256: [], 512: []}
        floor = []
        ratio = {name: [] for name in ("basic", "old", "cpp", "std")}
        for label in PANEL:
            cell = manifest["cases"][label]
            count = max(1, 4194304 // int(label.split()[0]))
            arm = observations[label]

            clocks = {
                k: median(t.cycles for t in series.values()) / (count * cell["lines"])
                for k, series in arm.items()
            }
            seq = min(clocks["linear"], clocks["one"])
            best = min(clocks[k] for k in READERS)
            ours = clocks["auto"]
            eligible = []
            for room, threshold in zip((256, 512), cell["thresholds"], strict=True):
                r = threshold[0] if threshold else None
                eligible.append(r or "-")
                if r and r <= seq:
                    forecast[room].append(
                        (max(ours / seq, seq / ours), ours / best, seq / best)
                    )
            floor.append(ours / best)
            for name, values in ratio.items():
                values.append(
                    median(t.ns / arm[name][k].ns for k, t in arm["auto"].items())
                )
            if table:
                print(
                    label,
                    reverse,
                    *eligible,
                    *(
                        f"{x:.4f}"
                        for x in [
                            seq,
                            best,
                            ours,
                            ours / seq,
                            ours / best,
                            *(a[-1] for a in ratio.values()),
                        ]
                    ),
                )
        print(
            f"Burst sweep {reverse} · {len(floor)} cells · candidate / control time (geometric)"
        )
        print(
            "  " + "  ".join(f"{k} {geometric_mean(v):.4f}" for k, v in ratio.items())
        )
        for room, group in forecast.items():
            miss = sum(factor > 1.2 for factor, _, _ in group)
            slow = sum(rel > 1.1 for _, rel, _ in group)
            spread = sum(r > 1.05 for _, _, r in group)
            print(
                f"  W={room}: {len(group)} eligible · {miss} outside 1.20× sequential · {slow} above 1.10× reader floor · {spread} price splits >5%"
            )
            success &= bool(group) and not (miss or slow)
    return success
