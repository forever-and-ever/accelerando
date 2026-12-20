"""Execute the consumer workspace gate from its Cargo manifest."""

import argparse
import tomllib
from pathlib import Path
from subprocess import run

ROOT = Path(__file__).resolve().parents[1]


def gate(mode: str) -> None:
    meta = tomllib.loads((ROOT / "Cargo.toml").read_text())["workspace"]["metadata"]
    task = meta["rust-starter"]
    if mode != "verify":
        for command in task["canonicalize_commands"]:
            run(command, cwd=ROOT, check=True)
        if mode == "fix":
            return
    policy = task["source_files"]
    for pattern in policy["include"]:
        for path in ROOT.glob(pattern):
            name = path.relative_to(ROOT)
            if any(name.full_match(glob) for glob in policy["exclude"]):
                continue
            if len(path.read_text().splitlines()) > policy["max_lines"]:
                raise ValueError(f"{name} exceeds {policy['max_lines']} lines")
    for check in ("format", "clippy", "test", "doc"):
        if check != "doc" or mode == "deep":
            run(task[f"{check}_command"], cwd=ROOT, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("verify", "check", "deep", "fix"))
    gate(parser.parse_args().mode)
