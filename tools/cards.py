"""Render accelerando.eternalist.moe into a directory: site/build OUT [CLAIMS].

Every figure on a card is derived. The receipt supplies the full symbol,
scope, obligations and checked endpoints.
An optional regional archive supplies validation scores and whole-call timings.
CLAIMS defaults to site/claims.toml.
"""

import csv
import json
import re
import shutil
import subprocess
import sys
import tomllib
from collections.abc import Iterable
from dataclasses import dataclass
from hashlib import sha256
from html import escape
from pathlib import Path
from typing import Any

import graviton
import neoverse as nv
import serializer
import series
import validate
from contract import rules
from gate import EVIDENCE, ROOT

SITE = ROOT / "site"
DOMAIN = "accelerando.eternalist.moe"
GITHUB = "https://github.com/forever-and-ever/accelerando"
REVISION = subprocess.run(
    ["git", "-C", ROOT, "rev-parse", "HEAD"], check=True, capture_output=True, text=True
).stdout.strip()
AXIS = (0.75, 1.15)  # Throughput against the witness: the span of every field.
TICKS = (0.8, 0.9, 1.0, 1.1)
SECTIONS = ("Theory", "Challenges")


@dataclass(frozen=True, slots=True)
class Contender:
    name: str
    flags: str
    ratios: tuple[float, ...]  # Throughput against the witness, one per shared launch.


@dataclass(frozen=True, slots=True)
class Theorem:
    name: str
    statement: str
    path: str
    line: int


@dataclass(frozen=True, slots=True)
class Witness:
    symbol: str
    size: int
    sha256: str
    listing: tuple[str, ...]
    instructions: int | None


@dataclass(frozen=True, slots=True)
class Archive:
    region: int
    errors: tuple[float, ...]
    measured: tuple[float, ...]
    contenders: tuple[Contender, ...]
    bet: str | None
    region_rules: str


@dataclass(frozen=True, slots=True)
class Claim:
    slug: str
    target: tuple[str, ...]
    model: str
    unit: str
    optimum: int | str
    theorem: Theorem
    witness: Witness
    rules: dict[str, list[dict[str, str]]]
    abi: str
    argument: str
    receipt: Path
    links: tuple[tuple[str, str], ...]
    replay: tuple[str, ...]
    trials: Archive | list[serializer.Build] | None


@dataclass(frozen=True, slots=True)
class Challenge:
    slug: str
    kernel: str
    gist: str
    prototype: tuple[str, ...]
    replacement: str
    links: tuple[tuple[str, str], ...]
    claims: tuple[Claim, ...]


def blob(path: str) -> str:
    local = (ROOT / path.partition("#")[0]).resolve()
    if not local.is_relative_to(ROOT) or not local.exists():
        raise ValueError(f"missing source: {path}")
    kind = "tree" if local.is_dir() else "blob"
    return f"{GITHUB}/{kind}/{REVISION}/{path}"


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
            if launch.unscored or manifest["instance_type"] != entry["target"][1]:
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


def archive(entry: Record, receipt: Record, model: Record) -> Archive:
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
    contenders = []
    for rival in entry["contenders"]:
        ratios = tuple(
            launch[symbol] / launch[rival["variant"]]
            for launch in launches
            if rival["variant"] in launch
        )
        if not ratios or min(ratios) < AXIS[0] or max(ratios) > AXIS[1]:
            raise ValueError(
                f"{entry['slug']}: missing or off-scale {rival['variant']}"
            )
        contenders.append(Contender(rival["name"], rival["flags"], ratios))
    return Archive(
        region=old["lower"],
        errors=errors,
        region_rules="semantics.md#"
        + ("x86-64" if receipt["isa"] == "x86_64" else "aarch64")
        + "-region",
        measured=tuple(launch[symbol] for launch in launches),
        contenders=tuple(sorted(contenders, key=lambda item: -max(item.ratios))),
        bet=entry.get("bet"),
    )


def claim(entry: Record, slug: str) -> Claim:
    path = ROOT / entry["receipt"]
    receipt = json.loads(path.read_text())
    measured = "region" in entry
    profile = receipt["format"] == "accelerando/function-profile/v1"
    if profile and (measured or slug != "json-prefix" or "instructions" in receipt):
        raise ValueError(f"{path}: incompatible cost profile")
    if "bar" in entry or entry.get("bet") not in (None, "withdrawn", "paused"):
        raise ValueError("a live bet needs a separate measurement contract")
    if (
        (not profile and receipt["format"] != "accelerando/function/v1")
        or receipt["result"] != slug
        or receipt["contract_sha256"]
        != sha256((ROOT / "semantics.md").read_bytes()).hexdigest()
        or receipt["rules"] != rules(receipt["contract"], receipt["abi"])
    ):
        raise ValueError(f"{path}: stale or incompatible function contract")
    if not re.fullmatch(r"[a-z0-9-]+", entry["slug"]):
        raise ValueError("bad card address")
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
    line, statement = next(
        (number, text.partition(" :=")[0])
        for number, text in enumerate((ROOT / proof).read_text().splitlines(), 1)
        if text.startswith(f"theorem {name} : {kind} ")
    )
    symbol = receipt["symbol"]
    source = symbol["source"]
    links = [("Source", source), ("Lower bound", entry["floor"])]
    if entry["transfer"] != entry["floor"]:
        links.append(("Transfer", entry["transfer"]))
    trials: Archive | list[serializer.Build] | None = None
    if profile:
        inline = receipt["inline"]
        if not all(
            inline[k] in receipt["axioms"]
            for k in ("optimal", "exact_cost", "transfer", "substitution")
        ):
            raise ValueError(f"{path}: missing inline proof")
        trials = serializer.replay(symbol["sha256"], inline["sha256"])
        links.extend([("Inline", inline["source"]), ("Inline proof", inline["proof"])])
        links.extend([("Rust", "kernels/json/scan.rs"), ("Data", entry["evidence"])])
    if measured:
        trials = archive(entry, receipt, model)
        links.extend([("Region", entry["region"]), ("Data", entry["evidence"])])
    return Claim(
        slug=entry["slug"],
        target=tuple(entry["target"]),
        model=model["id"],
        unit=receipt["unit"],
        optimum=model["lower"],
        theorem=Theorem(name, statement, proof, line),
        witness=Witness(
            symbol=symbol["name"],
            size=symbol["bytes"],
            sha256=symbol["sha256"],
            listing=tuple((ROOT / source).read_text().splitlines()),
            instructions=receipt.get("instructions"),
        ),
        abi=receipt["abi"],
        rules=receipt["rules"],
        argument=entry["argument"],
        receipt=path,
        links=tuple(links),
        replay=tuple(entry["replay"]),
        trials=trials,
    )


def challenge(entry: Record) -> Challenge:
    declaration = re.search(
        rf"^(?:int|void|size_t) {re.escape(entry['prototype'])}\([^;]*;",
        (ROOT / entry["header"]).read_text(),
        re.MULTILINE,
    )
    if declaration is None:
        raise ValueError(f"{entry['slug']}: missing prototype")
    claims = tuple(claim(target, entry["slug"]) for target in entry["claim"])
    if not re.fullmatch(r"[a-z0-9-]+", entry["slug"]):
        raise ValueError("bad contract address")
    if not claims or len({c.slug for c in claims}) != len(claims):
        raise ValueError(f"{entry['slug']}: missing or duplicate card")
    for c in claims:
        if c.rules["function"] != claims[0].rules["function"]:
            raise ValueError(
                f"{entry['slug']}: different calls require separate contracts"
            )
    return Challenge(
        slug=entry["slug"],
        kernel=entry["kernel"],
        gist=entry["gist"],
        prototype=tuple(declaration[0].splitlines()),
        replacement=entry["replacement"],
        links=(
            ("Example", entry["example"]),
            ("Specification", entry["specification"]),
            ("Semantics", entry["semantics"]),
        ),
        claims=claims,
    )


def span(values: Iterable[float], spec: str) -> str:
    low, high = (format(bound(values), spec) for bound in (min, max))
    return low if low == high else f"{low}–{high}"


def at(ratio: float) -> str:
    return f"{100 * (ratio - AXIS[0]) / (AXIS[1] - AXIS[0]):.2f}%"


def listing(lines: Iterable[str], kind: str = "") -> str:
    return f'<pre class="listing{kind}">{"".join(f"<span>{escape(line)}</span>" for line in lines)}</pre>'


def ledger(rows: Iterable[tuple[str, str]]) -> str:
    return f'<dl class="facts ledger">{"".join(f"<div><dt>{term}</dt><dd>{text}</dd></div>" for term, text in rows)}</dl>'


def keys(links: Iterable[tuple[str, str]]) -> str:
    return "".join(f'<a class="key" href="{href}">{label}</a>' for label, href in links)


def obligations(rows: Iterable[dict[str, str]]) -> str:
    return ledger(
        (
            escape(r["rule"]),
            f'{escape(r["obligation"])} <span class="reason">{escape(r["reason"])}</span>',
        )
        for r in rows
    )


def field(witness: Witness, archive: Archive) -> str:
    def row(who: str, ratios: tuple[float, ...], ours: str = "") -> str:
        return (
            f'<span class="who{ours}">{who}</span><span class="n{ours}">{max(ratios):.3f}</span>'
            f'<span class="plot{ours}"><i style="--lo:{at(min(ratios))};--hi:{at(max(ratios))}"></i></span>'
        )

    rows = [
        row(escape(witness.symbol), (1.0,), " ours"),
        *(
            row(
                f"{escape(rival.name)} <small>{escape(rival.flags)}</small>",
                rival.ratios,
            )
            for rival in archive.contenders
        ),
    ]
    ticks = "".join(f'<i style="--at:{at(tick)}">{tick}</i>' for tick in TICKS)
    return (
        f'<div class="field" style="--rows:{len(rows)};--one:{at(1)}">'
        '<span class="lbl">Throughput</span><span class="lbl n">Best ×</span><span class="lbl better">faster →</span>'
        f'<span class="bounds"></span>{"".join(rows)}<span class="axis">{ticks}</span></div>'
    )


def fold(name: str, digest: str, body: str) -> str:
    return (
        f'<details><summary><span class="lbl">{name}</span><span>{escape(digest)}</span></summary>'
        f"<div>{body}</div></details>"
    )


def figure(label: str, value: str | int, unit: str, style: str = "") -> str:
    return f'<div class="{style}"><dt>{label}</dt><dd>{value}</dd><dd>{unit}</dd></div>'


def throughput(builds: list[serializer.Build]) -> str:
    text = (
        "<p>Patch throughput relative to each control. Above 1× favors the patch. "
        "Sink uses the same private buffer with the stock scanner.</p>"
    )
    for build in builds:
        label = "x86-64-v3" if build.target == "v3" else "Generic x86-64"
        rows = []
        for case in serializer.SIZES:
            scores = [launch[case] for launch in build.primary]
            name = {"citm_catalog": "CITM", "texts": "Tweet texts"}.get(
                case, case.capitalize()
            )
            cells = [
                span([v.stock for v in scores], ".3f"),
                span([v.control for v in scores], ".3f"),
                span([v.sink for v in scores], ".3f"),
            ]
            values = "".join(
                f"<td>{cell.replace('–', '–<wbr>')}</td>" for cell in cells
            )
            rows.append(f'<tr><th scope="row">{name}</th>{values}</tr>')
        text += (
            f'<table class="samples"><caption>{label}</caption>'
            "<thead><tr><th>Input</th><th>1.0.157</th><th>PR #1366</th><th>Sink</th></tr></thead>"
            f"<tbody>{''.join(rows)}</tbody></table>"
        )
    return text + (
        "<p>Twitter, CITM and Canada are whole documents. Numbers are clean string lengths in bytes. "
        "Dispatch, allocation and writes count.</p>"
        "<p>Ranges span six launches on two m8a.medium instances. Each launch reports the median "
        "of 24 paired time ratios. The v3 sink control slowed sharply in one launch.</p>"
    )


def card(claim: Claim) -> str:
    witness, theorem, trials = claim.witness, claim.theorem, claim.trials
    archive = trials if isinstance(trials, Archive) else None
    chip, *rest = claim.target
    rest.append(claim.model.split("/")[-1])
    chips = " ".join(f"<span>{escape(part)}</span>" for part in rest)
    stamp = plot = definition = ""
    cells = [
        figure(
            "Function min", escape(str(claim.optimum)), escape(claim.unit), "optimum"
        )
    ]
    folds = [
        fold(
            "Rules",
            claim.abi,
            obligations(
                [
                    *claim.rules["function"],
                    *claim.rules["platform"],
                    *claim.rules["interface"],
                    *claim.rules["common"],
                ]
            ),
        ),
        fold(
            "Proof",
            theorem.name,
            f"<p>{escape(claim.argument)}</p>"
            f"{listing([theorem.statement], ' plain')}"
            f'<a href="{blob(theorem.path)}#L{theorem.line}">{escape(theorem.path)}:{theorem.line}</a>',
        ),
        fold(
            "Assembly",
            f"{witness.symbol} · {witness.size} B",
            f"{listing(witness.listing)}"
            + ledger(
                [
                    *(
                        [("Executed", f"{witness.instructions:,} instructions")]
                        if archive and witness.instructions is not None
                        else []
                    ),
                    ("SHA-256", witness.sha256),
                ]
            ),
        ),
    ]
    if archive:
        worst = max(archive.errors)
        missed = sum(x > validate.LIMIT for x in archive.errors)
        if archive.bet:
            stamp = f'<span class="stamp">Bet {archive.bet}</span>'
        elif missed:
            stamp = '<span class="stamp broken">Clock failed</span>'
        cells.extend(
            [
                figure("Region min", archive.region, claim.unit),
                figure("Measured", span(archive.measured, ".0f"), "cycles / call"),
                figure(
                    "Region error",
                    f"{worst:.3f}×",
                    "worst holdout",
                    "failed" if missed else "",
                ),
            ]
        )
        plot = field(witness, archive)
        folds.insert(
            1,
            fold(
                "Trials",
                f"{missed}/{len(archive.errors)} above {validate.LIMIT}×",
                "<p>Median user cycles per call, including the caller loop. One stripe repeats on warm contiguous pages. After warmup the output already matches the answer.</p>"
                "<p>Each mark spans the throughput ratios from launches that measured both functions. The number is the highest ratio.</p>"
                f'<p>The <a href="{blob(archive.region_rules)}">inline region</a> ends before the return. It must preserve additional live registers. '
                "The error test uses the archived region forecasts and harness, not the function certificate.</p>",
            ),
        )
    elif isinstance(trials, list):
        definition = "<p>d counts bytes through the first escape, or the entire input on a miss. Timings: EPYC 9R45.</p>"
        twitter = [t["twitter"] for b in trials for t in b.primary]
        cells.extend(
            [
                figure("Inline min", "0 / 1", "empty / 1–31 B"),
                figure(
                    "Twitter JSON",
                    span([r.stock for r in twitter], ".2f") + "×",
                    "vs stock",
                ),
                figure(
                    "Twitter JSON",
                    span([r.control for r in twitter], ".3f") + "×",
                    "vs PR #1366",
                ),
            ]
        )
        folds.insert(
            1,
            fold(
                "Inline",
                "Short slices · no return load",
                "<p>At most one window is needed. Changing the first byte can change the answer on every nonempty input. The mask suppresses all reads outside the slice. On a miss, the first inactive lane supplies a zero byte at the slice length.</p>"
                + obligations(claim.rules["inline"]),
            ),
        )
        folds.insert(
            0,
            fold("Throughput", "serde_json::to_vec · EPYC 9R45", throughput(trials)),
        )
        folds.insert(
            1,
            fold(
                "Replace",
                "serde_json 1.0.157",
                f'<p><a href="{blob("examples/json/")}">Patch serde_json</a> for AVX-512 hosts. Only ASCII triggers a split. The writer preserves fragments, escape kinds and errors. The private Vec sink assumes serialization is independent of the writer type.</p>'
                "<p>The stock scan remains available, but the AVX2-only fallback regressed on some inputs.</p>",
            ),
        )
    else:
        if witness.instructions is None:
            raise ValueError("missing fixed instruction count")
        cells.extend(
            [
                figure("Code", witness.size, "bytes"),
                figure("Executed", witness.instructions, "instructions"),
            ]
        )
    folds.append(fold("Replay", "Check linked bytes", listing(claim.replay, " shell")))
    links = [
        ("Receipt", f"{claim.slug}.json"),
        *((name, blob(path)) for name, path in claim.links),
    ]
    return (
        f'<article class="gauntlet" id="{claim.slug}"><header><div><h2>{escape(chip)}</h2>'
        f"<p>{chips}</p>{definition}</div>{stamp}</header>"
        f'<dl class="cells">{"".join(cells)}</dl>{plot}<div class="folds">{"".join(folds)}</div>'
        f'<footer class="keys">{keys(links)}</footer></article>'
    )


def writ(challenge: Challenge) -> str:
    sources = "".join(
        f'<a href="{blob(path)}">{label}</a>' for label, path in challenge.links
    )
    targets = keys(
        (escape(claim.target[0]), f"{challenge.slug}/#{claim.slug}")
        for claim in challenge.claims
    )
    return (
        f'<article class="writ" id="{challenge.slug}"><header><div><h2>{escape(challenge.kernel)}</h2>'
        f"<p>{escape(challenge.gist)}</p></div></header>"
        f'<section><div class="rubric"><span class="lbl">Contract</span><span>{sources}</span></div>'
        f"{listing(challenge.prototype, ' plain')}{obligations(challenge.claims[0].rules['function'])}</section>"
        f"<section>{ledger([('Replace', escape(challenge.replacement))])}</section>"
        f'<footer><span class="lbl">Targets</span><span class="keys">{targets}</span></footer></article>'
    )


def page(home: str, path: str, title: str, description: str, body: str) -> str:
    """A whole document at path, whose links reach the site root through home."""
    nav = "".join(
        f'<a href="{home}{section.lower()}/"{' aria-current="true"' if path.startswith(f"/{section.lower()}/") else ""}>{section}</a>'
        for section in SECTIONS
    )
    return f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<title>{escape(title)}</title>
<meta name="description" content="{escape(description)}">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta property="og:type" content="website">
<meta property="og:title" content="{escape(title)}">
<meta property="og:description" content="{escape(description)}">
<meta property="og:url" content="https://{DOMAIN}{path}">
<link rel="canonical" href="https://{DOMAIN}{path}">
<link rel="icon" href="{home}favicon.svg">
<link rel="stylesheet" href="{home}galley.css">
</head>
<body>
<header class="bezel"><a class="mark" href="{home}">Accelerando</a><nav>{nav}<a href="{GITHUB}">Source</a></nav></header>
<main>
{body}
<footer class="colophon">Revision <a href="{GITHUB}/commit/{REVISION}">{REVISION[:7]}</a> · MIT-0</footer>
</main>
</body>
</html>
"""


def main(out: Path, claims: Path) -> None:
    if out.exists():
        if (
            not (out / ".nojekyll").is_file()
            or not (out / "CNAME").is_file()
            or (out / "CNAME").read_text().strip() != DOMAIN
        ):
            raise SystemExit(f"{out} exists and is not a previous build")
        shutil.rmtree(out)
    shutil.copytree(SITE / "fonts", out / "fonts")
    shutil.copy(SITE / "galley.css", out)
    (out / "CNAME").write_text(f"{DOMAIN}\n")
    (out / ".nojekyll").touch()
    (out / "favicon.svg").write_text(
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 16 16">'
        '<path fill="#f7f5ee" d="M0 0h16v16H0z"/><path fill="#a8306a" d="M4 4h8v8H4z"/></svg>\n'
    )
    prose = tomllib.loads((SITE / "prose.toml").read_text())
    challenges = [
        challenge(entry) for entry in tomllib.loads(claims.read_text())["challenge"]
    ]
    if len({c.slug for c in challenges}) != len(challenges):
        raise ValueError("repeated challenge")
    byline, lede, theory = prose["byline"], prose["lede"], prose["theory"]
    contents = ledger(
        [
            ("Theory", f'<a href="theory/">{theory["title"]}</a>'),
            (
                "Probe bounds",
                f'<a href="{blob("examples/scans.md")}">JSON escaping and ASCII detection</a>',
            ),
            (
                "Challenges",
                "<br>".join(
                    f'<a href="challenges/#{each.slug}">{escape(each.kernel)}</a>'
                    for each in challenges
                ),
            ),
        ]
    )
    pages = {
        "index.html": page(
            "./",
            "/",
            f"Accelerando: {byline}",
            lede,
            f'<section class="masthead"><h1>Accelerando</h1><p>{byline}</p><p class="lede">{lede}</p>{contents}</section>',
        ),
        "theory/index.html": page(
            "../",
            "/theory/",
            f"{theory['title']} · Accelerando",
            lede,
            f'<article class="paper"><h1>{theory["title"]}</h1>'
            f"{''.join(f'<p>{paragraph}</p>' for paragraph in theory['body'])}</article>",
        ),
        "challenges/index.html": page(
            "../",
            "/challenges/",
            "Challenges · Accelerando",
            f"The contract and ABI of each kernel: {', '.join(each.kernel for each in challenges)}.",
            f'<div class="writs"><h1>Challenges</h1>{"".join(writ(each) for each in challenges)}</div>',
        ),
        "404.html": page(
            "/",
            "/404.html",
            "Accelerando",
            "No such page.",
            '<section class="masthead"><h1>404</h1></section>',
        ),
    } | {
        f"challenges/{each.slug}/index.html": page(
            "../../",
            f"/challenges/{each.slug}/",
            f"{each.kernel} · Accelerando",
            f"{each.kernel}: worst-case cost on {', '.join(target.target[0] for target in each.claims)}.",
            f'<header class="heading"><h1>{escape(each.kernel)}</h1><a class="key" href="../#{each.slug}">Contract</a></header>'
            f'<div class="gauntlets">{"".join(card(target) for target in each.claims)}</div>',
        )
        for each in challenges
    }
    for path, text in pages.items():
        (out / path).parent.mkdir(parents=True, exist_ok=True)
        (out / path).write_text(text)
    for each in challenges:
        for target in each.claims:
            shutil.copyfile(
                target.receipt, out / "challenges" / each.slug / f"{target.slug}.json"
            )


if __name__ == "__main__":
    match sys.argv[1:]:
        case [out]:
            main(Path(out), SITE / "claims.toml")
        case [out, claims]:
            main(Path(out), Path(claims))
        case _:
            raise SystemExit(__doc__)
