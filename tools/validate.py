"""Replay linked controls and score the frozen cohorts."""

import sys
from collections import Counter
from dataclasses import dataclass, fields
from enum import StrEnum
from hashlib import sha256
from pathlib import Path
from statistics import median
from subprocess import check_output, run

from gate import BULK, EVIDENCE, ROOT, Prices, assemble, lean
from linked import Image
from lower import sample

LIMIT = 1.2
WRAPPER = 4
type Timings = dict[str, float]


class Model(StrEnum):
    V1 = "hot-v1"
    V2 = "hot-v2"
    V3 = "hot-v3"
    V4 = "hot-v4"

    def predict(self, p: Prices) -> int:
        match self:
            case Model.V1:
                return p.v1
            case Model.V2:
                return p.v2 + WRAPPER
            case Model.V3:
                return p.v3 + WRAPPER
            case Model.V4:
                return p.v4 + WRAPPER


@dataclass(frozen=True, slots=True)
class Baseline:
    cohort: str
    predicted: Prices
    digest: str


type Cases = dict[str, Baseline]


def baseline() -> Cases:
    result: Cases = {}
    for line in (EVIDENCE / "baseline.tsv").read_text().splitlines()[1:]:
        name, role, *prices, digest = line.split("\t")
        if name in result:
            raise ValueError(f"duplicate kernel: {name}")
        result[name] = Baseline(role, Prices(*map(int, prices)), digest)
    roles = Counter(b.cohort for b in result.values())
    if roles != {
        "legacy": 9,
        "fit": 42,
        "diagnostic": 1,
        "holdout": 13,
        "challenge": 8,
        "pressure": 9,
        "serial": 6,
        "blind": 8,
        "final": 8,
    }:
        raise ValueError(f"unexpected cohorts: {roles}")
    return result


def cohort(cases: Cases, *roles: str) -> set[str]:
    return {name for name, b in cases.items() if b.cohort in roles}


def identify(image: Image, cases: Cases) -> None:
    for name, b in cases.items():
        if sha256(image.function(name)).hexdigest() != b.digest:
            raise ValueError(f"{name}: bytes differ from measured function")


def replay(
    tmp: Path, image: Image, cases: Cases, sweep: Model | None = None
) -> dict[str, list[int]]:
    """Return each clock's work coordinates, or sweep prices when calibrating."""
    identify(image, cases)
    traces = tmp / "traces.jsonl"
    with traces.open("w") as dest:
        for name in cases:
            print(sample(image, name), file=dest)
    modes = [] if sweep is None else [sweep]
    rows = lean("--run", ROOT / "tools/Replay.lean", traces, *modes).splitlines()
    width = len(fields(Prices))
    detail: dict[str, list[int]] = {}
    for line, (case, b) in zip(rows, cases.items(), strict=True):
        name, *values = line.split()
        if name != case or Prices(*map(int, values[:width])) != b.predicted:
            raise ValueError(f"{case}: expected {b.predicted}, got {line}")
        detail[name] = list(map(int, values[width:]))
    return detail


def batch_cycles(path: Path, cases: set[str]) -> dict[str, int]:
    values: dict[str, dict[int, int]] = {name: {} for name in cases}
    header, *lines = path.read_text().splitlines()
    if header != "round\tvariant\tcalls\tcycles":
        raise ValueError(f"{path}: unexpected header")
    for line in lines:
        trial, name, reps, count = line.split("\t")
        j, calls, cycles = int(trial), int(reps), int(count)
        if name not in values or j in values[name] or calls != 10000 or cycles <= 0:
            raise ValueError(f"{path}: invalid sample {line}")
        values[name][j] = cycles
    for name, samples in values.items():
        if samples.keys() != set(range(27)):
            raise ValueError(f"{path}: incomplete rounds for {name}")
    return {name: int(median(trials.values())) for name, trials in values.items()}


def timings(path: Path, cases: set[str]) -> Timings:
    return {n: total / 10000 for n, total in batch_cycles(path, cases).items()}


def factor(prediction: int, actual: float) -> float:
    return max(prediction / actual, actual / prediction)


def training(cases: Cases, model: Model) -> Timings:
    if model == Model.V2:
        data = timings(
            EVIDENCE / "fit.tsv", cohort(cases, "legacy", "fit", "diagnostic")
        )
    elif model == Model.V3:
        data = timings(
            EVIDENCE / "challenge.tsv",
            cohort(cases, "legacy", "fit", "diagnostic", "holdout", "challenge"),
        )
        data.update(
            timings(
                EVIDENCE / "pressure.tsv",
                cohort(cases, "pressure")
                | {"b2", "scalar64", "memacc", "memroll64", "patch64"},
            )
        )
        data.update(
            timings(
                EVIDENCE / "serial.tsv",
                cohort(cases, "serial") | {"patch64", "memroll64"},
            )
        )
    elif model == Model.V4:
        data = timings(EVIDENCE / "transfer.tsv", set(cases) - cohort(cases, "final"))
    else:
        raise ValueError("no parameter sweep for hot-v1")
    del data["sse"]
    return data


def calibrate(tmp: Path, cases: Cases, model: Model) -> None:
    data = training(cases, model)
    fit = {n: b for n, b in cases.items() if n in data}
    trials = replay(tmp, Image.read(assemble(tmp, list(fit))), fit, model)
    label, settings = {
        Model.V2: ("scheduler slots", range(20, 41, 2)),
        Model.V3: ("extra RMW entries", range(5)),
        Model.V4: ("RMW result lag", range(3)),
    }[model]
    for k, row in zip(settings, zip(*trials.values(), strict=True), strict=True):
        error, case = max(
            (factor(p + WRAPPER, data[name]), name)
            for name, p in zip(trials, row, strict=True)
        )
        print(f"{k} {label}  {error:.4f}×  {case}")


def score(
    cases: Cases,
    model: Model,
    label: str,
    actual: Timings,
    names: set[str],
    *,
    diagnostic: bool = False,
) -> set[str]:
    errors = {
        n: factor(model.predict(cases[n].predicted), actual[n]) for n in sorted(names)
    }
    case = max(errors, key=errors.__getitem__)
    misses = {n for n, x in errors.items() if x > LIMIT}
    status = "control" if diagnostic else "FAIL" if misses else "pass"
    print(
        f"{model} {label}: {status}, {len(misses)}/{len(names)} above {LIMIT}×, worst {errors[case]:.4f}× ({case})",
        file=sys.stderr,
    )
    return misses


def history(cases: Cases) -> None:
    """Fail the replay if a published miss vanishes with its old model or cohort."""
    legacy = cohort(cases, "legacy")
    original = timings(EVIDENCE / "zen2.tsv", legacy)
    old = legacy | cohort(cases, "fit", "holdout", "diagnostic")
    audit = timings(EVIDENCE / "audit.tsv", old)
    challenge = cohort(cases, "challenge")
    fresh = timings(EVIDENCE / "challenge.tsv", old | challenge)
    fit2 = training(cases, Model.V2)
    fit3 = training(cases, Model.V3)
    transfer = timings(EVIDENCE / "transfer.tsv", set(cases) - cohort(cases, "final"))
    for model, label, samples, names, expected in (
        (Model.V1, "original", original, legacy - {"rebuild", "indexed"}, 0),
        (Model.V1, "audit", audit, old - legacy, 32),
        (Model.V2, "fit", fit2, set(fit2), 0),
        (Model.V2, "holdout", audit, cohort(cases, "holdout"), 0),
        (Model.V2, "challenge", fresh, challenge, 1),
        (Model.V3, "fit", fit3, set(fit3), 0),
        (Model.V3, "relinked", transfer, set(fit3), 1),
        (Model.V3, "holdout", transfer, cohort(cases, "blind"), 2),
    ):
        if len(score(cases, model, label, samples, names)) != expected:
            raise ValueError(f"{model} {label}: historical result changed")


def evaluate(
    cases: Cases, model: Model, *, new: Path | None = None, table: bool = False
) -> set[str]:
    measured = timings(new or EVIDENCE / "holdout.tsv", set(cases))
    if table:
        print(
            "variant\tcohort\tv1\tv2\tv3\tv4\tmedian\tfactor1\tfactor2\tfactor3\tfactor4"
        )
        for name, base in cases.items():
            m = measured[name]
            predictions = [version.predict(base.predicted) for version in Model]
            print(
                name,
                base.cohort,
                *predictions,
                f"{m:.2f}",
                *(f"{factor(p, m):.4f}" for p in predictions),
                sep="\t",
            )
    control = cohort(cases, "diagnostic")
    unseen = cohort(cases, "final")
    misses = score(cases, model, "known", measured, set(cases) - unseen - control)
    misses |= score(cases, model, "holdout", measured, unseen)
    score(cases, model, "clean SSE", measured, control, diagnostic=True)
    return misses


def measure(exe: Path, dest: Path) -> None:
    if dest.exists():
        raise FileExistsError(dest)
    run(["squeue", "--noheader", "--format=%P %T %C"], check=True)
    data = check_output(
        [
            "srun",
            "--partition=timing",
            "--exact",
            "--ntasks=1",
            "--cpus-per-task=1",
            "--cpu-bind=threads",
            "--mem=512M",
            "--time=00:03:00",
            "-J",
            "raid5",
            exe,
            "measure",
        ],
        text=True,
    )
    with dest.open("x") as out:
        out.write(data)


def differential(exe: Path) -> None:
    run([*BULK, exe], check=True)
