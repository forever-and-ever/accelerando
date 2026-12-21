"""Replay the original function receipts and the trials paired with them."""

import csv
import json
import re
import tomllib
from hashlib import sha256
from pathlib import Path
from typing import Any

import graviton
import neoverse as nv
import serializer
import series
import validate
from contract import rules
from gate import EVIDENCE, ROOT

type Record = dict[str, Any]
type Launches = list[dict[str, float]]


def samples(
    entry: Record, symbol: Record, model: Record
) -> tuple[Launches, tuple[float, ...]]:
    """Validate the archived symbol before comparing same-launch medians."""
    name, digest = symbol["name"], symbol["sha256"]
    family = model["id"].split("/")[2]
    if family == "zen2":
        clock = validate.Model(model["id"].split("/")[-1])
        cases = validate.baseline()
        if cases[name].digest != digest or clock != validate.Model.V4:
            raise ValueError("wrong Zen 2 witness or holdout clock")
        actual = validate.timings(EVIDENCE / "holdout.tsv", set(cases))
        errors = tuple(
            validate.factor(clock.predict(cases[key].predicted), actual[key])
            for key in validate.cohort(cases, "final")
        )
        legacy = validate.cohort(cases, "legacy")
        return [validate.timings(EVIDENCE / "zen2.tsv", legacy)], errors

    core = nv.CORES.index(family)
    host = graviton.CHIPS[core][0]
    runs = json.loads((nv.RECORD / "runs.json").read_text())
    launches = []
    errors = []
    for suite in ("reserve", "trial"):
        with (nv.RECORD / f"{suite}.tsv").open() as file:
            identity = next(file).rstrip().split("\t")[1]
            clock_digest = next(file).rstrip().split("\t")[1]
            rows = {row["variant"]: row for row in csv.DictReader(file, delimiter="\t")}
        if rows[name]["sha256"] != digest:
            raise ValueError(f"{suite}: measured function differs from certificate")
        if suite == "trial" and clock_digest != model["model_sha256"]:
            raise ValueError("trial clock differs from region")
        counts = {key: int(row["instructions"]) for key, row in rows.items()}
        cohort = {k: v for k, v in runs.items() if k.startswith(f"{host}-{suite}-")}
        if len(cohort) != 2:
            raise ValueError(f"{host}: incomplete {suite} archive")
        for label, manifest in cohort.items():
            launch = series.read(
                nv.RECORD / f"{label}.tsv.gz",
                identity,
                counts,
                audited=True,
                digest=manifest["samples_sha256"],
            )
            if launch.unscored or manifest["instance_type"] != entry["instance"]:
                raise ValueError(f"{label}: unscored or mismatched processor")
            launches.append(
                {
                    key: sample.cycles / series.CALLS
                    for key, sample in launch.samples.items()
                }
            )
            if suite == "trial":
                errors.extend(
                    launch.samples[key].factor(int(row[f"cycles_v{3 - core}"]))
                    for key, row in rows.items()
                    if key not in graviton.ANCHORS
                )
    return launches, tuple(errors)


def archive(entry: Record, receipt: Record, model: Record) -> None:
    region = json.loads((ROOT / entry["region"]).read_text())
    old = next(m for m in region["models"] if m["id"] == model["id"])
    symbol = receipt["symbol"]["name"]
    if (
        old["clock_sha256"] != model["model_sha256"]
        or old["lower"] != old["upper"]
        or region["contract_sha256"] != receipt["contract_sha256"]
        or region["region"]["start"] != symbol
        or region["isa"] != receipt["isa"]
    ):
        raise ValueError(f"{entry['slug']}: archive does not match function")
    launches, errors = samples(entry, receipt["symbol"], model)
    if f"{max(errors):.4f}" not in (ROOT / entry["evidence"]).read_text():
        raise ValueError(
            f"{entry['slug']}: held-out error differs from published archive"
        )
    for variant in entry["controls"]:
        ratios = [
            launch[symbol] / launch[variant] for launch in launches if variant in launch
        ]
        if not ratios or min(ratios) < 0.75 or max(ratios) > 1.15:
            raise ValueError(f"{entry['slug']}: {variant} outside recorded range")


def source(path: str) -> Path:
    local = (ROOT / path.partition("#")[0]).resolve()
    if not local.is_relative_to(ROOT) or not local.exists():
        raise ValueError(f"missing source: {path}")
    return local


def claim(entry: Record, slug: str) -> list[Record]:
    path = source(entry["receipt"])
    receipt = json.loads(path.read_text())
    measured = "region" in entry
    profile = receipt["format"] == "accelerando/function-profile/v1"
    if profile and (measured or slug != "json-prefix" or "instructions" in receipt):
        raise ValueError(f"{path}: incompatible cost profile")
    if (
        (not profile and receipt["format"] != "accelerando/function/v1")
        or receipt["result"] != slug
        or receipt["contract_sha256"]
        != sha256((ROOT / "semantics.md").read_bytes()).hexdigest()
        or receipt["rules"] != rules(receipt["contract"], receipt["abi"])
    ):
        raise ValueError(f"{path}: stale or incompatible function contract")
    if not re.fullmatch(r"[a-z0-9-]+", entry["slug"]):
        raise ValueError("bad target name")
    (model,) = [m for m in receipt["models"] if m["id"] == entry["model"]]
    if model["lower"] != model["upper"] or not all(
        name in receipt["axioms"]
        for name in (
            model["theorem"],
            receipt["correctness"],
            receipt["substitution"],
            receipt["transfer"],
        )
    ):
        raise ValueError(f"{path}: no checked optimum")
    name = model["theorem"].rpartition(".")[2]
    proof = receipt["proof"]
    kind = "ProfileOptimal" if profile else "WorstOptimal"
    if not any(
        text.startswith(f"theorem {name} : {kind} ")
        for text in source(proof).read_text().splitlines()
    ):
        raise ValueError(f"{path}: missing {name}")
    symbol = receipt["symbol"]
    source(symbol["source"])
    source(entry["floor"])
    source(entry["transfer"])
    if profile:
        inline = receipt["inline"]
        if not all(
            inline[k] in receipt["axioms"]
            for k in ("optimal", "exact_cost", "transfer", "substitution")
        ):
            raise ValueError(f"{path}: missing inline proof")
        source(inline["source"])
        source(inline["proof"])
        source("kernels/json/scan.rs")
        source(entry["evidence"])
        serializer.replay(symbol["sha256"], inline["sha256"])
    elif measured:
        archive(entry, receipt, model)
    elif "instructions" not in receipt:
        raise ValueError(f"{path}: missing fixed instruction count")
    return receipt["rules"]["function"]


def unique(entries: list[Record]) -> list[Record]:
    if not entries or len({e["slug"] for e in entries}) != len(entries):
        raise ValueError("missing or duplicate function receipt")
    return entries


def replay() -> None:
    index = tomllib.loads((ROOT / "archive/functions.toml").read_text())
    for entry in unique(index["challenge"]):
        slug = entry["slug"]
        for key in ("example", "specification", "semantics"):
            source(entry[key])
        if not re.fullmatch(r"[a-z0-9-]+", slug) or not re.search(
            rf"^(?:int|void|size_t) {re.escape(entry['prototype'])}\([^;]*;",
            source(entry["header"]).read_text(),
            re.MULTILINE,
        ):
            raise ValueError(f"{slug}: missing prototype")
        first, *others = [claim(c, slug) for c in unique(entry["claim"])]
        if any(contract != first for contract in others):
            raise ValueError(f"{slug}: inconsistent function contracts")


if __name__ == "__main__":
    replay()
