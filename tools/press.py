"""Render the research site from this checkout: site/build OUT."""

import csv
import re
import shutil
import subprocess
import sys
from html import escape
from pathlib import Path

import prepstudy as prep

ROOT = Path(__file__).resolve().parents[1]
SITE = ROOT / "site"
HOST = "accelerando.eternalist.moe"
GITHUB = "https://github.com/forever-and-ever/accelerando"
REVISION = subprocess.check_output(
    ["git", "-C", ROOT, "rev-parse", "HEAD"], text=True
).strip()
NAV = {
    "/": "Accelerando",
    "/prep/": "AV1",
    "/theory/": "Method",
    "/stores/": "Stores",
    "/utf8/": "UTF-8",
}


def race() -> str:
    """Plot all 32 widening alternatives against each guest's own reference."""
    with (SITE / "data/stores.csv").open() as file:
        trials = list(csv.DictReader(file))
    rows = []
    for guest in "ABC":
        times = {
            r["variant"]: int(r["user_cycles"]) / int(r["calls"])
            for r in trials
            if r["guest"] == guest and r["test"] in {"reference", "rival"}
        }
        base = times.pop("strip_p8_u32_64")
        rates = sorted(base / time for time in times.values())
        if len(rates) != 32 or not 0.8 <= rates[0] <= rates[-1] <= 1.2:
            raise ValueError(f"guest {guest}: widening trial count or plot range")
        ticks = "".join(f'<i style="left:{250 * (r - 0.8):.3f}%"></i>' for r in rates)
        rows.append(
            f'<tr><th scope="row">{guest}</th><td>{rates[-1]:.4f}×</td>'
            f'<td><span class="meter track" aria-hidden="true">'
            f'<span class="run"></span>{ticks}</span></td></tr>'
        )
    return "\n".join(rows)


def source(match: re.Match[str]) -> str:
    path = match[1]
    if not (ROOT / path).resolve().is_relative_to(ROOT) or not (ROOT / path).is_file():
        raise ValueError(f"missing source: {path}")
    return f"{GITHUB}/blob/{REVISION}/{path}"


def store_order() -> str:
    vms = prep.archive("cross")
    rows = []

    def times(group: tuple[prep.Total, ...]) -> tuple[float, float]:
        calls = sum(x.calls for x in group)
        return sum(x.cycles for x in group) / calls, sum(x.ns for x in group) / calls

    for mask, group in zip(
        (0x55, 0xC6), zip(*prep.crossed(vms)[0], strict=True), strict=True
    ):
        cycles, ns = times(group)
        diagram = "".join(
            '<i class="single"></i>' if mask >> i & 1 else "<i></i>" for i in range(8)
        )
        rows.append(
            f'<tr><th scope="row">{mask:02x}</th>'
            f'<td><span class="order" aria-hidden="true">{diagram}</span></td>'
            f"<td>{cycles:.1f}</td><td>{ns:.1f}</td></tr>"
        )
    return f"""<figure>
<table class="pairs" aria-label="Matched AV1 store patterns, pooled over four guests">
<thead><tr><th scope="col">Mask</th><th scope="col">Stores →</th>
<th scope="col">Cycles</th><th scope="col">ns</th></tr></thead><tbody>
{"".join(rows)}
</tbody></table>
<figcaption>One box per 32 bytes. A divided box means two stores. Times per block, including the call loop.</figcaption>
</figure>"""


def sweep() -> str:
    guests = prep.archive("teeth")
    rows = []
    for k in range(9):
        dots = []
        for mask in range(256):
            if mask.bit_count() != k:
                continue
            cells = [panel[prep.HOT][str(mask)] for panel in guests.values()]
            cycles = sum(c.cycles for c in cells) / sum(c.calls for c in cells)
            dots.append(
                f'<i style="left:{(cycles - 256) / 2.56:.3f}%" title="{mask:02x} · {cycles:.1f}"></i>'
            )
        rows.append(
            f'<tr><th scope="row">{k}</th><td>{len(dots)}</td>'
            f'<td><span class="track">{"".join(dots)}</span></td></tr>'
        )
    return f"""<figure class="sweep">
<table class="race" aria-label="User cycles per block by number of split stores">
<thead><tr><th scope="col">Splits</th><th scope="col">Variants</th><th scope="col">Cycles per block →</th></tr></thead>
<tbody>{"".join(rows)}</tbody>
<tfoot><tr><td colspan="2"></td><td><div class="scale"><span>256</span><span>320</span><span>384</span><span>448</span><span>512</span></div></td></tr></tfoot>
</table>
<figcaption>One mark per mask, pooled over three guests with page-aligned inputs. Marks overlap. All variants tie at 256 ticks in cast-v1.</figcaption>
</figure>"""


def crossover() -> str:
    rows = []
    for guest, panel in prep.archive("cross").items():
        pairs = prep.crossed_guest(guest, panel)
        minimum = min(f.advantage(s) for f, s in pairs)
        fast, slow = zip(*pairs, strict=True)
        calls = sum(x.calls for x in fast)
        rows.append(
            f'<tr><th scope="row">{guest.upper()}</th>'
            f"<td>{sum(x.cycles for x in fast) / calls:.1f}</td>"
            f"<td>{sum(x.cycles for x in slow) / calls:.1f}</td>"
            f"<td>{float(minimum):.3f}×</td></tr>"
        )
    return f"""<table class="ledger figures">
<caption>Pooled user cycles per block · smallest speedup across placements and both clocks</caption>
<thead><tr><th scope="col">Guest</th><th scope="col">55</th><th scope="col">c6</th><th scope="col">Minimum</th></tr></thead>
<tbody>{"".join(rows)}</tbody>
</table>"""


def isolate() -> str:
    trials = prep.archive("cut")
    rows = []
    for label, form in (
        ("Original loop", "original"),
        ("Shifts detached", "detached"),
        ("No loop loads", "fixed"),
        ("Adds instead", "integer"),
        ("Stores only", "stores"),
        ("+8 shifts before", "before"),
        ("+8 shifts after", "after"),
        ("+8 adds", "add"),
    ):
        cells = []
        for mask in (0x55, 0xC6):
            group = prep.cut_cells(trials, form, mask)
            average = sum(x.cycles for x in group) / sum(x.calls for x in group)
            cells.append(f"<td>{average:.1f}</td>")
        rows.append(f'<tr><th scope="row">{label}</th>{"".join(cells)}</tr>')
    return f"""<table class="ledger figures">
<caption>User cycles per block · three fresh guests · two input offsets</caption>
<thead><tr><th scope="col">Per lap</th><th scope="col">55</th><th scope="col">c6</th></tr></thead>
<tbody>{"".join(rows)}</tbody>
</table>"""


def reference() -> str:
    rows = []
    for guest, panel in prep.archive("panel").items():
        cells = []
        for name in ("regular", "bilin", "prep", "guard"):
            x = panel[prep.HOT][name]
            cells.append(f"<td>{x.cycles / x.calls:.1f}</td>")
        rows.append(f'<tr><th scope="row">{guest.upper()}</th>{"".join(cells)}</tr>')
    return f"""<table class="ledger figures">
<caption>Hot inputs · 64-byte stride · user cycles per block on three other guests</caption>
<thead><tr><th scope="col">VM</th><th scope="col">Regular</th><th scope="col">Bilinear</th><th scope="col">Paired</th><th scope="col">Guarded</th></tr></thead>
<tbody>{"".join(rows)}</tbody>
</table>"""


def copy(path: Path) -> tuple[str, str, str]:
    lines = []
    protected = False
    for number, line in enumerate(path.read_text().splitlines(), 1):
        for tag in re.finditer(r"<!--\s*/?human\b.*?(?:-->|$)", line):
            if tag[0] != ("<!-- /human -->" if protected else "<!-- human -->"):
                raise ValueError(
                    f"{path}:{number}: malformed or unbalanced human marker"
                )
            protected = not protected
        text = line.replace("<!-- human -->", "").replace("<!-- /human -->", "")
        if text.strip() or text == line:
            lines.append(text)
    if protected:
        raise ValueError(f"{path}: missing <!-- /human -->")
    title, summary, *body = lines
    return title, summary, "\n".join(body)


def page(route: str, title: str, description: str, body: str) -> str:
    nav = "".join(
        f'<a href="{url}"{' aria-current="page"' if route == url else ""}>{label}</a>'
        for url, label in NAV.items()
        if url != "/"
    )
    title = escape(title)
    description = escape(description)
    return f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<title>{title}</title>
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="description" content="{description}">
<meta property="og:type" content="website">
<meta property="og:title" content="{title}">
<meta property="og:description" content="{description}">
<meta property="og:url" content="https://{HOST}{route}">
<link rel="canonical" href="https://{HOST}{route}">
<link rel="icon" href="/favicon.svg">
<link rel="stylesheet" href="/draught/draught.css">
<link rel="stylesheet" href="/press.css">
</head>
<body>
<header class="bezel">
<a class="mark" href="/">Accelerando</a>
<nav>{nav}<a href="{GITHUB}">Source</a></nav>
</header>
<main class="stage">
{re.sub(r"source:([\w./-]+)", source, body)}
</main>
<footer><a href="{GITHUB}/commit/{REVISION}">{REVISION[:7]}</a> · MIT-0</footer>
</body>
</html>
"""


def publish(out: Path) -> None:
    if out.exists():
        if (
            not (out / ".nojekyll").is_file()
            or (out / "CNAME").read_text().strip() != HOST
        ):
            raise SystemExit(f"{out} is not a previous build")
        shutil.rmtree(out)
    shutil.copytree(SITE / "draught", out / "draught")
    shutil.copytree(SITE / "data", out / "data")
    for name in ("press.css", "favicon.svg"):
        shutil.copyfile(SITE / name, out / name)
    (out / "CNAME").write_text(f"{HOST}\n")
    (out / ".nojekyll").touch()
    for route in NAV:
        name = route.strip("/") or "index"
        title, summary, body = copy(SITE / f"{name}.html")
        if route in ("/", "/prep/"):
            body = body.replace("<!-- store order -->", store_order())
        if route == "/prep/":
            body = body.replace("<!-- split sweep -->", sweep())
            body = body.replace("<!-- address crossover -->", crossover())
            body = body.replace("<!-- isolated operations -->", isolate())
            body = body.replace("<!-- reference times -->", reference())
        if route == "/stores/":
            body = body.replace("<!-- widening trials -->", race())
        target = out / route.strip("/")
        target.mkdir(exist_ok=True)
        (target / "index.html").write_text(page(route, title, summary, body))
    (out / "404.html").write_text(
        page(
            "/404.html",
            "Page not found · Accelerando",
            "Page not found.",
            '<h1>Page not found</h1><a href="/">Current research</a>',
        )
    )
    for path in (
        "challenges",
        "challenges/json-prefix",
        "challenges/sad16",
        "challenges/raid5",
    ):
        target = out / path
        target.mkdir()
        (target / "index.html").write_text(
            '<!doctype html><html lang="en"><meta charset="utf-8">'
            '<title>Accelerando</title><link rel="icon" href="/favicon.svg">'
            '<meta http-equiv="refresh" content="0; url=/">'
            f'<link rel="canonical" href="https://{HOST}/">'
            '<a href="/">Current research</a></html>\n'
        )


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    publish(Path(sys.argv[1]))
