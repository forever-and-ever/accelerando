"""Bind A64 realizations to PMU launches. Scoring never pools machines or launches."""

import json
import re
from collections import Counter
from hashlib import sha256
from math import sqrt
from pathlib import Path

import arm
import neoverse as nv
from distinguish import Entry, ranking
from gate import lean
from linked import Image
from series import Launch, contents, read

CHIPS = (("g5", "c9g.medium", "0x410fd841"), ("g4", "c8g.medium", "0x410fd4f1"))
ANCHORS = {"rebuild", nv.WITNESS}
COMPILERS = {
    "reserve": {"generic", "n1", "tuned", "native2", "native3"},
    "trial": {"gcc_generic", "gcc_native", "unrolled_generic", "unrolled_native"},
}
PILOT = "v1"
HOLDOUTS = tuple(r.suites[-1] for r in nv.Revision)


def probe(tmp: Path, suite: str, output: Path) -> None:
    if suite == PILOT:
        arm.replay(tmp)
        path = tmp / "graviton"
    else:
        nv.replay(tmp, (suite,))
        path = tmp / suite
    data = path.read_bytes()
    with output.open("xb") as dest:
        dest.write(data)
    output.chmod(0o700)
    print(f"{sha256(data).hexdigest()}  {output}")


def identify(path: Path, core: int) -> str:
    raw = contents(path)
    digest = sha256(raw).hexdigest()
    for label, record in json.loads((nv.RECORD / "runs.json").read_text()).items():
        if record["samples_sha256"] == digest and label.split("-")[0] != CHIPS[core][0]:
            raise ValueError(f"{label} did not run on {nv.CORES[core]}")
    header = raw.partition(b"\n")[0]
    for suite in (PILOT, *nv.SUITES):
        if header == f"cohort\t{identity(suite)}".encode():
            return suite
    raise ValueError(f"{path}: unknown measurement cohort")


def identity(suite: str) -> str:
    return arm.cohort() if suite == PILOT else arm.suite_id(suite)


def expectations(cert: nv.Certificate, suite: str) -> dict[str, int]:
    return {n: cert.prices[n].instructions for n in nv.names(suite)}


def archive(pilot: arm.Seal, cert: nv.Certificate) -> dict[str, Launch]:
    index = json.loads((nv.RECORD / "runs.json").read_text())
    expected = Counter({("g5", PILOT): 1})
    for host, _, _ in CHIPS:
        for suite in nv.SUITES:
            expected[host, suite] = 2 if suite in HOLDOUTS else 1
    if Counter(tuple(label.split("-")[:2]) for label in index) != expected:
        raise ValueError("missing or unexpected Graviton launches")
    workers: dict[str, str] = {}
    launches: dict[str, Launch] = {}
    seen = set()
    for label, record in index.items():
        host, suite, *_ = label.split("-")
        if not re.fullmatch(r"g[45]-[a-z0-9]+(-[a-z])?", label):
            raise ValueError(f"invalid launch label: {label}")
        worker = record["worker_sha256"]
        digest = record["samples_sha256"]
        if (
            (host, record["instance_type"], record["midr"]) not in CHIPS
            or record["vcpus"] != 1
            or record["l1"] != "64K"
            or record["page_bytes"] != 4096
            or record["cohort"] != identity(suite)
            or not re.fullmatch("[0-9a-f]{64}", worker)
            or worker != workers.setdefault(suite, worker)
            or not re.fullmatch("[0-9a-f]{64}", digest)
            or digest in seen
        ):
            raise ValueError(
                f"{label}: unexpected CPU, worker, cohort or sample identity"
            )
        seen.add(digest)
        if suite == PILOT:
            path = arm.RECORD / "graviton5.tsv"
            instructions = {n: p.instructions for n, p in pilot.prices.items()}
        else:
            path = nv.RECORD / f"{label}.tsv.gz"
            instructions = expectations(cert, suite)
        launch = read(
            path, identity(suite), instructions, audited=suite != PILOT, digest=digest
        )
        if launch.unscored:
            raise ValueError(f"{label}: {launch.unscored}")
        launches[label] = launch
    return launches


def group(suite: str, name: str) -> str:
    if suite not in HOLDOUTS:
        return "calibration"
    if name in ANCHORS:
        return "anchors"
    if name in COMPILERS.get(suite, set()):
        return "compiler"
    return "hand"


def score(
    cert: nv.Certificate,
    revision: nv.Revision,
    core: int,
    label: str,
    suite: str,
    launch: Launch,
    *,
    table: bool,
) -> set[str]:
    prices = {n: cert.prices[n].cycles(core, revision) for n in launch.samples}
    if table and suite in HOLDOUTS:
        for role in ("anchors", "hand", "compiler"):
            subset = {n: p for n, p in prices.items() if group(suite, n) == role}
            if subset:
                print(f"{label}  {role}")
                launch.score(subset, role, table=True)
        table = False
    stage = "frozen" if suite == revision.suites[-1] else "fit"
    return launch.score(prices, f"{label} ({stage})", table=table)


def validate(
    tmp: Path,
    core: int,
    revision: nv.Revision | None,
    sample: tuple[Path, str] | None,
    *,
    table: bool,
) -> bool:
    if sample:
        samples, suite = sample
        if suite == PILOT:
            if revision is not None:
                raise ValueError("pilot samples require neoverse-v3 hot-v1")
            old = arm.replay(tmp)
            run = read(
                samples,
                arm.cohort(),
                {n: p.instructions for n, p in old.prices.items()},
                audited=False,
            )
            return not run.score(
                {n: p.cycles for n, p in old.prices.items()}, samples.name, table=table
            )
        if revision is None or suite not in revision.suites:
            raise ValueError("cohort is outside the model's recorded experiment")
        cert = nv.replay(tmp, (suite,))
        run = read(samples, identity(suite), expectations(cert, suite), audited=True)
        return not score(cert, revision, core, samples.name, suite, run, table=table)
    pilot = arm.replay(tmp)
    cert = nv.replay(tmp)
    launches = archive(pilot, cert)
    if revision is None:
        return not launches["g5-v1"].score(
            {n: p.cycles for n, p in pilot.prices.items()}, "g5-v1", table=table
        )
    print(nv.model_id(core, revision))
    passed = True
    for suite in revision.suites:
        for label, launch in launches.items():
            if label.split("-")[:2] != [CHIPS[core][0], suite]:
                continue
            if score(cert, revision, core, label, suite, launch, table=table):
                passed = False
    return passed


def collision(tmp: Path, launches: dict[str, Launch]) -> None:
    image = Image.read(tmp / "order", machine=183)
    a, b = (list(nv.body(image, name)) for name in ("spread8", "burst"))
    proof = [
        "import Accelerando",
        "open Accelerando AArch64 Validation",
        "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 5000000",
        "def key (xs : List Nat) := (program xs).map (fun p => p.path.map service16)",
        f"example : key {a} = key {b} := by decide +kernel",
    ]
    for host, _, _ in CHIPS:
        samples = launches[f"{host}-order"].samples
        lo, hi = samples["spread8"].cycles, samples["burst"].cycles
        proof.append(f"""example (d n : Nat) (pos : d > 0) :
  ¬ (Fits 6 5 n (d * {lo}) ∧ Fits 6 5 n (d * {hi})) :=
  incompatible (by decide +kernel) pos n""")
        print(
            f"{host}  spread8 / burst  identical address-blind traces, error floor {sqrt(hi / lo):.4f}×"
        )
    src = tmp / "ArmCollision.lean"
    src.write_text("\n".join(proof) + "\n")
    lean(src)


def rankings(tmp: Path, cert: nv.Certificate, launches: dict[str, Launch]) -> str:
    groups: dict[str, list[Entry]] = {}
    for label, launch in launches.items():
        chip, suite, *_ = label.split("-")
        if suite == PILOT:
            continue
        core = next(i for i, (host, _, _) in enumerate(CHIPS) if chip == host)
        entries = []
        for name, sample in launch.samples.items():
            p = cert.prices[name]
            entries.append(
                Entry.measured(
                    name, sample.cycles, p.cycles(core, nv.LATEST), p, p.axes
                )
            )
        groups[label] = entries
    return ranking(tmp, groups)


def ablations(cert: nv.Certificate, launches: dict[str, Launch]) -> str:
    """Price each intervention on the same launches, with no refitting."""
    counts = Counter()
    for label, launch in launches.items():
        chip, suite, *_ = label.split("-")
        if suite == PILOT:
            continue
        core = next(i for i, (host, _, _) in enumerate(CHIPS) if chip == host)
        split = "holdout" if suite == HOLDOUTS[-1] else "fit"
        for name, observed in launch.samples.items():
            price = cert.prices[name]
            baseline = price.cycles(core, nv.LATEST)
            counts[split] += 1
            for key, alternative in zip(
                nv.INTERVENTIONS, price.ablated[core], strict=True
            ):
                counts[split, key, "changed"] += alternative != baseline
                counts[split, key, "closer"] += observed.factor(
                    alternative
                ) < observed.factor(baseline)
                counts[split, key, "missed"] += not observed.fits(alternative)
    rows = ["removed\tsplit\tcomparisons\tchanged\tcloser\tabove_1.2"]
    for key in nv.INTERVENTIONS:
        for split in ("fit", "holdout"):
            rows.append(
                f"{key}\t{split}\t{counts[split]}\t{counts[split, key, 'changed']}\t"
                f"{counts[split, key, 'closer']}\t{counts[split, key, 'missed']}"
            )
    return "\n".join(rows) + "\n"


def check(tmp: Path) -> None:
    pilot = arm.replay(tmp)
    cert = nv.replay(tmp)
    launches = archive(pilot, cert)
    pilot.report()
    first = launches["g5-v1"].score(
        {n: p.cycles for n, p in pilot.prices.items()}, "g5-v1", table=False
    )
    if first != {
        "rebuild",
        "pair32",
        "pair128",
        "staged64",
        "tree64",
        "single16",
        "single64",
        "single128",
    }:
        raise ValueError("Graviton5 pilot falsification did not reproduce")
    collision(tmp, launches)
    if rankings(tmp, cert, launches) != (nv.RECORD / "ranking.tsv").read_text():
        raise ValueError("Neoverse ranking results differ")
    if ablations(cert, launches) != (nv.RECORD / "ablation.tsv").read_text():
        raise ValueError("Neoverse ablation results differ")
    for rev in nv.Revision:
        for core, (host, _, _) in enumerate(CHIPS):
            print(nv.model_id(core, rev), "lower = upper =", cert.endpoints[rev][core])
            for label, launch in launches.items():
                chip, suite, *_ = label.split("-")
                if chip != host or suite not in rev.suites:
                    continue
                expected = set()
                if suite == rev.suites[-1]:
                    expected = (
                        {"stripe3", "stripe5", "columns"},
                        {"crossfeed" if core == 0 else "octaves"},
                        set(),
                    )[rev]
                    misses = score(cert, rev, core, label, suite, launch, table=False)
                else:
                    misses = launch.misses(
                        {n: cert.prices[n].cycles(core, rev) for n in launch.samples}
                    )
                if misses != expected:
                    raise ValueError(
                        f"{label}: {rev.version(core)} misses {sorted(misses)}, expected {sorted(expected)}"
                    )
