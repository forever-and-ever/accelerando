"""Counter evidence: verify whole launches, then score each case in isolation."""

import csv
import gzip
import re
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
from statistics import median, quantiles

ROUNDS = 27
CALLS = 10_000
CALLER = 9
HEADER = "round\tvariant\tcalls\tns\tcycles\tenabled\trunning"


@dataclass(frozen=True, slots=True)
class Batch:
    ns: int
    cycles: int
    enabled: int
    running: int
    instructions: int | None


@dataclass(frozen=True, slots=True)
class Sample:
    ns: float
    cycles: int
    spread: float

    def factor(self, predicted: int) -> float:
        actual = self.cycles
        estimate = predicted * CALLS
        return max(actual / estimate, estimate / actual)

    def fits(self, predicted: int) -> bool:
        actual = self.cycles
        estimate = predicted * CALLS
        return 5 * max(estimate, actual) <= 6 * min(estimate, actual)


def contents(path: Path) -> bytes:
    data = path.read_bytes()
    return gzip.decompress(data) if path.suffix == ".gz" else data


@dataclass(frozen=True, slots=True)
class Launch:
    samples: dict[str, Sample]
    unscored: str | None = None

    def misses(self, predictions: dict[str, int]) -> set[str]:
        return {
            name
            for name, n in predictions.items()
            if self.unscored or not self.samples[name].fits(n)
        }

    def score(
        self, predictions: dict[str, int], label: str, *, table: bool
    ) -> set[str]:
        if table:
            print("variant\tmodel\tmedian_ns\tmedian_cycles\tiqr_pct\tfactor")
            for name, prediction in predictions.items():
                sample = self.samples[name]
                result = (
                    "-\t-\t-"
                    if self.unscored
                    else (
                        f"{sample.cycles / CALLS:.2f}\t{sample.spread:.2f}\t{sample.factor(prediction):.4f}"
                    )
                )
                print(f"{name}\t{prediction}\t{sample.ns:.2f}\t{result}")
        if self.unscored:
            print(f"{label}: unscored ({self.unscored})")
            return set(predictions)
        errors = {name: self.samples[name].factor(n) for name, n in predictions.items()}
        misses = self.misses(predictions)
        worst = max(errors, key=errors.__getitem__)
        print(
            f"{label}: {len(misses)}/{len(predictions)} above 1.2×, "
            f"worst {errors[worst]:.4f}× ({worst})"
        )
        return misses


def read(
    path: Path,
    identity: str,
    expected: dict[str, int],
    *,
    audited: bool,
    digest: str | None = None,
) -> Launch:
    raw = contents(path)
    if digest and sha256(raw).hexdigest() != digest:
        raise ValueError(f"{path}: sample integrity failure")
    cohort, meta, header, *rows = raw.decode("ascii").splitlines()
    if cohort != f"cohort\t{identity}":
        raise ValueError(f"{path}: wrong cohort")
    status = re.fullmatch(r"cpu\t(\d+)\tperf_errno\t(\d+)", meta)
    if not status or header != HEADER + ("\tinstructions" if audited else ""):
        raise ValueError(f"{path}: invalid counter header")
    errno = int(status[2])
    reason = f"perf_event_open errno {errno}" if errno else None
    samples: dict[str, dict[int, Batch]] = {name: {} for name in expected}
    for row in csv.reader(rows, delimiter="\t", quoting=csv.QUOTE_NONE):
        if len(row) != 7 + audited:
            raise ValueError(f"{path}: malformed row")
        trial, name, calls, ns, cycles, enabled, running, *extra = row
        if not all(
            n.isdecimal() for n in (trial, calls, ns, cycles, enabled, running, *extra)
        ):
            raise ValueError(f"{path}: invalid counter value")
        j = int(trial)
        batch = Batch(
            int(ns),
            int(cycles),
            int(enabled),
            int(running),
            int(extra[0]) if audited else None,
        )
        if (
            name not in samples
            or j in samples[name]
            or int(calls) != CALLS
            or batch.ns <= 0
            or not 0 <= batch.running <= batch.enabled
            or batch.cycles < 0
            or (errno and (batch.cycles or batch.enabled or batch.instructions))
        ):
            raise ValueError(f"{path}: invalid sample {name} round {j}")
        if not errno and (
            not batch.cycles or not batch.running or batch.running != batch.enabled
        ):
            reason = "missing or multiplexed CPU cycles"
        if batch.instructions is not None and not errno:
            target = (expected[name] + CALLER) * CALLS
            if abs(batch.instructions - target) * 100 > target:
                reason = f"retired instruction count disagrees for {name}"
        samples[name][j] = batch
    result = {}
    for name, series in samples.items():
        if series.keys() != set(range(ROUNDS)):
            raise ValueError(f"{path}: incomplete rounds for {name}")
        lo, mid, hi = quantiles([q.cycles for q in series.values()])
        elapsed = median(q.ns for q in series.values()) / CALLS
        result[name] = Sample(elapsed, int(mid), 100 * (hi - lo) / mid if mid else 0)
    return Launch(result, reason)
