"""Render the research site from this checkout: site/build OUT."""

import csv
import re
import shutil
import subprocess
import sys
from html import escape
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SITE = ROOT / "site"
HOST = "accelerando.eternalist.moe"
GITHUB = "https://github.com/forever-and-ever/accelerando"
REVISION = subprocess.check_output(
    ["git", "-C", ROOT, "rev-parse", "HEAD"], text=True
).strip()
NAV = {
    "/": "Accelerando",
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
        if route == "/":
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
