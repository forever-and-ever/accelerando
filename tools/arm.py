"""Bind an AArch64 executable and its controls to the Neoverse V3 clock."""

import json
import re
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
from statistics import median
from subprocess import run

from gate import (
    BULK,
    CALIBRATION,
    EVIDENCE,
    KERNEL,
    ROOT,
    Counts,
    Platform,
    check_axioms,
    lean,
    raid5_receipt,
)
from linked import Image
from validate import LIMIT, factor

TARGET = "accelerando/aarch64/neoverse-v3/hot-v1"
SOURCE = KERNEL / "aarch64/rebuild.S"
LAB = CALIBRATION / "aarch64"
RECORD = EVIDENCE / "neoverse-v3"
RET = bytes.fromhex("c0035fd6")
THEOREMS = (
    "Raid5.Arm.optimalV1",
    "Raid5.Arm.outputV1",
    "Raid5.Arm.adaptive",
    "Raid5.Arm.correct",
    "Raid5.accounted_iff",
    "NeoverseV3.HotV1.readLaw",
    "NeoverseV3.HotV1.writeLaw",
)


def cohort() -> str:
    return sha256((RECORD / "baseline.tsv").read_bytes()).hexdigest()


PROBE_FLAGS = (
    "--target=aarch64-linux-gnu",
    "-Werror",
    "-Wall",
    "-Wextra",
    "-O3",
    "-nostdlib",
    "-static",
    "-fuse-ld=lld",
    "-ffreestanding",
    "-fno-builtin",
    "-fno-stack-protector",
    "-Wl,--build-id=none",
)


def suite_id(suite: str) -> str:
    if not re.fullmatch("[a-z][a-z0-9]*", suite):
        raise ValueError("invalid cohort name")
    inputs = [
        SOURCE,
        KERNEL / "rebuild.h",
        LAB / "probe.c",
        LAB / "cases.h",
        LAB / "controls.S",
        LAB / f"{suite}.h",
        LAB / f"{suite}.S",
    ]
    if suite in {"blind", "reserve"}:
        inputs.append(SOURCE.with_name("rebuild256.S"))
    if suite == "reserve":
        inputs.extend([LAB / "compiler.c", LAB / "compiler.S"])
    files = {
        str(f.relative_to(ROOT)): sha256(f.read_bytes()).hexdigest() for f in inputs
    }
    contract = ["group-v1", *PROBE_FLAGS, "-DAUDIT", suite, files]
    return sha256(json.dumps(contract, separators=(",", ":")).encode()).hexdigest()


def assemble(tmp: Path, *, probe: bool, suite: str | None = None) -> Path:
    path = tmp / (suite or ("graviton" if probe else "rebuild-arm.o"))
    command: list[str | Path] = [*BULK, "clang"]
    if probe:
        identity = suite_id(suite) if suite else cohort()
        command.extend([*PROBE_FLAGS, f'-DCOHORT="{identity}"'])
        if suite:
            command.extend(["-DAUDIT", f'-DFLEET="{suite}.h"'])
        command.extend(
            ["-I", KERNEL, LAB / "probe.c", LAB / f"{suite or 'controls'}.S"]
        )
    else:
        command.extend(["--target=aarch64-linux-gnu", "-c"])
    run([*command, SOURCE, "-o", path], check=True)
    return path


def clock_digest() -> str:
    files = [
        "lean-toolchain",
        "Accelerando/Core/Capacity.lean",
        "Accelerando/ISA/AArch64/Decode.lean",
        "Accelerando/Models/Trace.lean",
        "Accelerando/Models/Span.lean",
        "Accelerando/Models/Resource.lean",
        "Accelerando/Models/Flow.lean",
        "Accelerando/Models/NeoverseV3/Lower.lean",
        "Accelerando/Models/NeoverseV3/HotV1.lean",
    ]
    return sha256(
        b"".join(sha256((ROOT / f).read_bytes()).digest() for f in files)
    ).hexdigest()


@dataclass(frozen=True, slots=True)
class Prediction(Counts):
    cycles: int
    span: int


@dataclass(frozen=True, slots=True)
class Seal:
    region: bytes
    prices: dict[str, Prediction]
    write_floor: int
    axioms: dict[str, list[str]]

    def receipt(self) -> dict[str, object]:
        p = self.prices["rebuild"]
        return raid5_receipt(
            Platform(
                "aarch64",
                "Advanced SIMD",
                "AAPCS64 (little-endian)",
                "Accelerando.Raid5.Arm",
                "AArch64",
            ),
            self.region,
            p,
            [
                {
                    "id": TARGET,
                    "clock_sha256": clock_digest(),
                    "lower": p.cycles,
                    "worst_case_write_bound": self.write_floor,
                    "upper": p.cycles,
                    "span": p.span,
                    "theorem": "Accelerando.Raid5.Arm.optimalV1",
                }
            ],
            self.axioms,
        )

    def baseline(self, image: Image) -> str:
        header = "variant\tinstructions\treads\twrites\tcycles\tspan\tsha256\n"
        return header + "".join(
            f"{name}\t{p.instructions}\t{p.reads}\t{p.writes}\t{p.cycles}\t{p.span}\t"
            f"{sha256(image.function(name)).hexdigest()}\n"
            for name, p in self.prices.items()
        )

    def report(self) -> None:
        p = self.prices["rebuild"]
        print(
            f"raid5  {len(self.region)} bytes  SHA-256 {sha256(self.region).hexdigest()}"
        )
        print(
            "Accelerando.Raid5.Arm.Eligible: adaptive reads; full AArch64 refinement assumed"
        )
        print(
            f"{TARGET}  lower = upper = {p.cycles} cycles  (read floor {p.cycles}, write floor {self.write_floor}, span {p.span})"
        )


def certify(tmp: Path, path: Path, *, probe: bool = False) -> Seal:
    image = Image.read(path, machine=183)
    names = ["rebuild"]
    if probe:
        names = re.findall(r"^X\((\w+)\)$", (LAB / "cases.h").read_text(), re.MULTILINE)
        if not names or names[0] != "rebuild" or len(names) != len(set(names)):
            raise ValueError("invalid control list")
    bodies = [image.function(name) for name in names]
    if any(not body.endswith(RET) for body in bodies):
        raise ValueError("expected A64 ret")
    regions = [list(body[: -len(RET)]) for body in bodies]
    if image.offset("rebuild", "rebuild_end") != len(regions[0]):
        raise ValueError("expected ret immediately after rebuild_end")
    source = (ROOT / "tools/ArmSeal.lean").read_text()
    linked = tmp / "LinkedArm.lean"
    linked.write_text(
        source + f"\nexample : Raid5.Arm.image = {regions[0]} := by rfl\n"
        f"#eval prices {regions}\n"
    )
    lines = lean(linked).splitlines()
    axioms = check_axioms(lines[: len(THEOREMS)], THEOREMS)
    bound, write_floor = map(int, lines[len(THEOREMS)].split())
    prices = {
        name: Prediction(*map(int, line.split()))
        for name, line in zip(names, lines[len(THEOREMS) + 1 :], strict=True)
    }
    if prices["rebuild"].cycles != bound:
        raise ValueError("linked trace differs from the proven price")
    return Seal(bytes(regions[0]), prices, write_floor, axioms)


def replay(tmp: Path, *, output: Path | None = None) -> Seal:
    path = assemble(tmp, probe=True)
    seal = certify(tmp, path, probe=True)
    if seal.receipt() != json.loads((RECORD / "raid5.json").read_text()):
        raise ValueError("Neoverse V3 receipt mismatch")
    if (
        seal.baseline(Image.read(path, machine=183))
        != (RECORD / "baseline.tsv").read_text()
    ):
        raise ValueError("AArch64 controls differ from frozen bytes or predictions")
    if output is not None:
        with output.open("xb") as dest:
            dest.write(path.read_bytes())
        output.chmod(0o700)
        print(f"{sha256(path.read_bytes()).hexdigest()}  {output}")
    return seal


def evaluate(seal: Seal, path: Path, *, table: bool) -> bool:
    identity, meta, header, *rows = path.read_text().splitlines()
    if identity != f"cohort\t{cohort()}":
        raise ValueError(f"{path}: wrong AArch64 cohort")
    info = re.fullmatch(r"cpu\t(\d+)\tperf_errno\t(\d+)", meta)
    if not info or header != "round\tvariant\tcalls\tns\tcycles\tenabled\trunning":
        raise ValueError(f"{path}: invalid counter header")
    errno = int(info[2])
    samples: dict[str, dict[int, tuple[int, int]]] = {name: {} for name in seal.prices}
    counted = not errno
    for row in rows:
        trial, name, *values = row.split("\t")
        j = int(trial)
        calls, ns, cycles, enabled, running = map(int, values)
        if (
            name not in samples
            or j in samples[name]
            or calls != 10000
            or ns <= 0
            or not 0 <= running <= enabled
            or cycles < 0
            or (errno and (cycles or enabled))
        ):
            raise ValueError(f"{path}: invalid sample {row}")
        counted &= cycles > 0 and running == enabled and running > 0
        samples[name][j] = ns, cycles
    if any(batch.keys() != set(range(27)) for batch in samples.values()):
        raise ValueError(f"{path}: incomplete rounds")
    errors: dict[str, float] = {}
    if table:
        print("variant\tmodel\tmedian_ns\tmedian_cycles\tfactor")
    for name, batch in samples.items():
        ns = median(pair[0] for pair in batch.values()) / 10000
        cycles = median(pair[1] for pair in batch.values()) / 10000
        predicted = seal.prices[name].cycles
        if counted:
            errors[name] = factor(predicted, cycles)
        if table:
            result = f"{cycles:.2f}\t{errors[name]:.4f}" if counted else "-\t-"
            print(f"{name}\t{predicted}\t{ns:.2f}\t{result}")
    if not errors:
        reason = (
            f"perf_event_open errno {errno}"
            if errno
            else "missing or multiplexed CPU cycles"
        )
        print(f"{path.name}: unscored ({reason})")
        return False
    worst = max(errors, key=lambda name: errors[name])
    misses = sum(e > LIMIT for e in errors.values())
    print(
        f"{path.name}: {misses}/{len(errors)} above {LIMIT}×, worst {errors[worst]:.4f}× ({worst})"
    )
    return not misses
