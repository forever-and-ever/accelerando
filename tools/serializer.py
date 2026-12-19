"""Replay paired serde_json timings. Ratios above one favor the patch."""

import csv
import json
import sys
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
from statistics import median

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "evidence/json"
SIZES = {
    "twitter": 466906,
    "texts": 31008,
    "citm_catalog": 500299,
    "canada": 2063469,
    "16": 18,
    "128": 130,
    "4096": 4098,
    "dense": 7170,
    "sparse": 4162,
}
ORDERS = tuple(
    row[i:] + row[:i]
    for row in (
        (0, 1, 2, 3),
        (2, 1, 0, 3),
        (1, 2, 0, 3),
        (0, 2, 1, 3),
        (2, 0, 1, 3),
        (1, 0, 2, 3),
    )
    for i in range(4)
)
FLAGS = {"generic": "", "v3": "-Ctarget-cpu=x86-64-v3"}


@dataclass(frozen=True, slots=True)
class Score:
    stock: float
    control: float
    sink: float
    cycles: tuple[float, ...]
    ns: tuple[float, ...]

    @property
    def best(self) -> float:
        return min(self.stock, self.control, self.sink)


def launch(path: Path) -> dict[str, Score]:
    with path.open() as f:
        data = csv.reader(f, delimiter="\t")
        if next(data, None) != [
            "case",
            "bytes",
            "round",
            "arm",
            "calls",
            "cycles",
            "ns",
        ]:
            raise ValueError(f"{path}: wrong columns")
        result = {}
        for name, n in SIZES.items():
            reps = min(65536, max(2, 4194304 // n))
            cycles: list[list[int]] = [[], [], [], []]
            times: list[list[int]] = [[], [], [], []]
            for j, order in enumerate(ORDERS):
                for arm in order:
                    row = next(data, [])
                    if (
                        len(row) != 7
                        or row[0] != f"json-{name}"
                        or list(map(int, row[1:5])) != [n, j, arm, reps]
                    ):
                        raise ValueError(
                            f"{path}:{data.line_num}: wrong case, size, round, arm or batch"
                        )
                    c, ns = map(int, row[5:])
                    if min(c, ns) <= 0:
                        raise ValueError(f"{path}:{data.line_num}: empty measurement")
                    cycles[arm].append(c)
                    times[arm].append(ns)
            stock, control, sink = (
                median(a / b for a, b in zip(ts, times[3], strict=True))
                for ts in times[:3]
            )
            result[name] = Score(
                stock,
                control,
                sink,
                tuple(median(x) / reps for x in cycles),
                tuple(median(x) / reps for x in times),
            )
        if next(data, None) is not None:
            raise ValueError(f"{path}: extra data")
    return result


@dataclass(frozen=True, slots=True)
class Build:
    target: str
    primary: tuple[dict[str, Score], ...]


def trials(*folders: Path) -> list[Build]:
    builds = []
    for target in FLAGS:
        primary = tuple(
            launch(folder / f"{target}-{i}.tsv")
            for folder in folders
            for i in range(1, 4)
        )
        builds.append(Build(target, primary))
    return builds


def accept(builds: list[Build]) -> None:
    for build in builds:
        for i, cases in enumerate(build.primary, 1):
            label = f"{build.target} launch {i}"
            if (
                cases["twitter"].best < 1.03
                or max(cases[k].best for k in ("texts", "4096")) < 1.10
            ):
                raise ValueError(f"{label}: insufficient caller gain")
            for name, score in cases.items():
                if 1 / score.best > 1.05:
                    raise ValueError(f"{label}: {name} took over 5% longer")


def manifest() -> str:
    sources = [
        "kernels/json/scan.S",
        "kernels/json/short.S",
        "kernels/json/scan.rs",
        *(
            f"examples/json/{f}"
            for f in (
                "prepare.py",
                "trial.py",
                "guard.c",
                "guard.S",
                "measure",
                "Trial.toml",
                "Cargo.lock",
                "race.rs",
                "verify.rs",
                "writer.rs",
                "sink.rs",
            )
        ),
        "evidence/json/builds.json",
        *(str(p.relative_to(ROOT)) for p in sorted(DATA.rglob("*.tsv"))),
    ]
    return "".join(
        f"{sha256((ROOT / name).read_bytes()).hexdigest()}  {name}\n"
        for name in sources
    )


def replay(symbol: str, inline: str) -> list[Build]:
    if (DATA / "SHA256SUMS").read_text() != manifest():
        raise ValueError(
            "serializer sources or measurements differ from the frozen trial"
        )
    record = json.loads((DATA / "builds.json").read_text())
    if record["symbol"] != symbol or record["inline"] != inline:
        raise ValueError("measured scanner differs from the certificate")
    for target, flags in FLAGS.items():
        build = record["primary"][target]
        if build["rustflags"] != flags or any(
            len(bytes.fromhex(build[k])) != 32 or build["sites"][k] < 1
            for k in ("verify", "race")
        ):
            raise ValueError(f"invalid {target} build")
    builds = trials(DATA / "a", DATA / "b")
    accept(builds)
    return builds


def report(builds: list[Build]) -> None:
    print(
        "Throughput vs stock / PR / sink; cycles and ns per call: stock, PR, sink, patch"
    )
    for build in builds:
        for i, cases in enumerate(build.primary, 1):
            print(f"{build.target} · launch {i}")
            for case, score in cases.items():
                metrics = "  ".join(
                    " ".join(f"{n:10.1f}" for n in row)
                    for row in (score.cycles, score.ns)
                )
                print(
                    f"{case:13} {score.stock:5.3f}× {score.control:5.3f}× {score.sink:5.3f}×  {metrics}"
                )


if __name__ == "__main__":
    if len(sys.argv) > 1:
        data = trials(*(Path(arg) for arg in sys.argv[1:]))
    else:
        proof = json.loads((DATA.parent / "json-prefix.json").read_text())
        data = replay(proof["symbol"]["sha256"], proof["inline"]["sha256"])
    report(data)
    accept(data)
