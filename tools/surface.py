"""Replay all placement classes and the two linked twelve-group loops."""

import json
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from pathlib import Path
from typing import Any

import banks
import bitmap
import cycles
from clockwork import DATA, digest, matches
from contract import rules
from cycles import Comparison, Roster, Score
from gate import ROOT, check_axioms, lean
from linked import Image

NAMESPACE = "accelerando/aarch64/neoverse-v3/banks-v1"
QUEUE = "accelerando/aarch64/neoverse-v3/queue-v1"
PROOFS = (
    "Joint.Arbiter.causal",
    "Joint.Arbiter.accounted",
    "Joint.Arbiter.stable",
    "Joint.Arbiter.meets_iff",
    "Clock.Duel.between",
    "Bitset.Spatial.small_blocks",
    "Bitset.Spatial.issued",
    "Bitset.Spatial.causal",
    "Bitset.Spatial.online",
    "Bitset.Spatial.Exchange.correct",
    "Bitset.Spatial.Exchange.separation",
    "Joint.Packet.capacity",
    "Joint.Repeats.allowance",
    "Palette.Sites.covered",
    "Bitset.Spatial.sample_keys",
    "Bitset.Spatial.correct",
    "Bitset.Spatial.admitted",
    "Bitset.Spatial.certified",
    "Bitset.Spatial.hard",
    "Bitset.Spatial.earliest",
    "Bitset.Spatial.fastest",
    "Bitset.Spatial.together",
    "Bitset.Spatial.interval",
    "Bitset.Spatial.Body.addresses",
    "Bitset.Spatial.Body.minimum",
    "Bitset.Spatial.Body.core",
    "Bitset.Spatial.Body.control",
    "Bitset.Spatial.Body.head",
    "Bitset.Spatial.Body.allowance",
)


@dataclass(frozen=True, slots=True)
class Atlas:
    result: dict[str, Any]
    roster: Roster

    def summary(self) -> dict[str, Any]:
        phases = self.result["phases"]
        return {
            "model": NAMESPACE,
            "symbols": self.result["symbols"],
            "loop_ticks_by_phase": {
                k: {symbol: p[symbol]["loop_ticks"] for symbol in bitmap.GRID}
                for k, p in phases.items()
            },
            "schedules_sha256": digest(json.dumps(phases, sort_keys=True).encode()),
        }

    def replay(self) -> None:
        if self.summary() != json.loads((DATA / "atlas.json").read_text()):
            raise ValueError(
                "linked schedules differ from evidence/schedule/atlas.json"
            )

    def report(self) -> None:
        print(f"{NAMESPACE}  AAPCS64  joint schedules  (model cycles)")
        print("Least single-call latency: 7  xor256_scalar")
        print("Least same-phase interval: xor256_stock  (relative input offsets / 16)")
        print("      " + " ".join(f"{n:>4}" for n in range(8)))
        for i in range(8):
            cells = []
            for j in range(8):
                p = self.result["phases"][f"{i}{j}"]["stock"]
                cells.append(
                    str(p["ticks"]) if p["calls"] == 1 else f"{p['ticks']}/{p['calls']}"
                )
            print(f"{i:>4}  " + " ".join(f"{c:>4}" for c in cells))
        print("Fresh sectors; fixed pointer residues mod 128 across independent calls")
        print(f"{QUEUE}  xor256_scalar  7 ticks from predecoded dispatch to drain")
        print(
            "Oldest-ready issue against unrestricted banks-v1 plans; see --json for decisions."
        )
        print("Accelerando.Bitset.Spatial.admits; arbitrary A64 projection assumed")
        for k in self.result.get("external", ()):
            print(f"external match: {k}")


def link(tmp: Path, exe: Path) -> dict[str, Any]:
    image = Image.read(exe, machine=183)
    proof = [
        "import Accelerando",
        "open Accelerando Bitset Spatial",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 2500000",
        *[f"#print axioms Accelerando.{n}" for n in PROOFS],
    ]
    symbols = {}
    for k, b in (("scalar", "scalar"), ("stock", "paired")):
        symbol = f"xor256_{k}"
        code = image.function(symbol)
        symbols[symbol] = {"size": len(code), "hex": code.hex(), "sha256": digest(code)}
        proof.append(f"example : Kernel.bytes .{k} = {list(code)} := by decide +kernel")
        name = f"grid_{k}"
        body = image.function(name)
        symbols[name] = {"size": len(body), "sha256": digest(body)}
        proof.append(
            f"example : Body.linked .{b} {list(body)} = true := by decide +kernel"
        )
    proof.extend(
        [
            (
                "example (p : Phase) (i : V3.Issue) : (machine i p).clock.Optimal "
                "(slice p) (Spatial.admits p) (Spatial.routine Kernel.scalar.bytes) 7 := earliest p i"
            ),
            (
                "example (p : Phase) (i : V3.Issue) : Joint.Fastest (machine i p) (slice p) "
                "(Spatial.admits p) (Spatial.routine Kernel.stock.bytes) (tier p).period (tier p).calls := fastest p i"
            ),
            (
                "example (p : Phase) : Clock.Duel (machine .ports p).clock (queue p) (slice p) "
                "(Spatial.admits p) (Spatial.routine Kernel.scalar.bytes) 7 := Spatial.causal p"
            ),
            "#eval IO.println Spatial.decisions.compress",
            "#eval IO.println Atlas.atlas.compress",
        ]
    )
    path = tmp / "Grid.lean"
    path.write_text("\n".join(proof) + "\n")
    *lines, decisions, output = lean(path).splitlines()
    data = json.loads(output)
    if set(data["phases"]) != {f"{a}{b}" for a, b in product(range(8), repeat=2)}:
        raise ValueError("expected a complete 8×8 relative phase table")
    decisions = json.loads(decisions)
    if decisions.keys() != data["phases"].keys() or any(
        len(steps) != 7 or steps[-1]["pending"] for steps in decisions.values()
    ):
        raise ValueError("missing causal decisions or undrained queue")
    return {
        "model": NAMESPACE,
        "policy": {
            "model": QUEUE,
            "symbol": "xor256_scalar",
            "latency": 7,
            "controller": "Accelerando.Joint.Arbiter.controller",
            "theorem": "Accelerando.Bitset.Spatial.causal",
            "observation": "One predecoded straight-line block of at most 16 beats and entry addresses, empty queues.",
            "adversary": "Allow any legal banks-v1 ports plan. No block bound or policy constraint on rivals.",
            "key": "3i = dispatch, 3i+1 = execution, 3i+2 = memory packet for normalized beat i.",
            "phases": decisions,
        },
        "scope": "function",
        "abi": "AAPCS64 / Linux",
        "contract": "Accelerando.Bitset.Spatial.slice",
        "competitors": "Accelerando.Bitset.Spatial.admits",
        "latency": "Accelerando.Bitset.Spatial.earliest",
        "interval": "Accelerando.Bitset.Spatial.fastest",
        "profile": "ports",
        "rules": rules("Bitmap function", "AAPCS64"),
        "contract_sha256": digest((ROOT / "semantics.md").read_bytes()),
        "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "assumptions": [
            "The decoded leaf effects agree with AArch64. Other implementations project to locally accounted paths.",
            "The timed machine uses optimistic issue with a 16-byte bank every 128 bytes and shared setup for paired Q stores.",
            "Independent invocations require fresh sectors. Every call in the train has the same pointer residues modulo 128.",
        ],
        "axes": {
            "ab": "(a - dst)/16 and (b - dst)/16 modulo 8",
            "solo": "cycles from dispatch to completion including RET",
            "ticks/calls": "cycles per independent invocation",
            "loop_ticks": "cycles per twelve outputs in steady state",
        },
        "symbols": symbols,
        "axioms": check_axioms(lines, PROOFS),
        **data,
    }


def certify(tmp: Path, path: Path | None = None) -> Atlas:
    exe = tmp / "grid"
    roster = bitmap.grid(exe)
    result = link(tmp, exe)
    if path is not None:
        result["external"] = matches(
            path, result["symbols"], tuple(f"xor256_{k}" for k in bitmap.GRID)
        )
    return Atlas(result, roster)


TRIAL = ("grid-a", "grid-b")
SEEN = {*banks.ROTATIONS, *product((0, 2, 4, 6), repeat=2)}


def relative(a: int, b: int, d: int) -> str:
    return f"{(a - d) % 8}{(b - d) % 8}"


def compare(atlas: Atlas, samples: Path | None = None) -> list[Score]:
    observed = (
        {samples.name: cycles.read(samples, atlas.roster)}
        if samples
        else cycles.holdout(atlas.roster, TRIAL, ".tsv.gz")
    )
    rows = []
    novel = []
    groups: dict[str, list[Comparison]] = {}
    for a, b, d in product(range(8), repeat=3):
        key = relative(a, b, d)
        layout = f"{a}{b}{d}"
        phase = atlas.result["phases"][key]
        line = "cross" if d % 4 == 3 else "within"
        for k in bitmap.GRID:
            per = Fraction(phase[k]["loop_ticks"], bitmap.GROUPS)
            for name, pts in observed.items():
                case = Comparison(name, layout, k, per, pts[f"grid_{k}_{layout}"])
                rows.append(case)
                groups.setdefault(f"{k}/{line}", []).append(case)
                if ((a - d) % 8, (b - d) % 8) not in SEEN:
                    novel.append(case)
    return [
        Score("banks-v1/ports", rows),
        Score("unseen phases", novel),
        *[Score(name, v) for name, v in groups.items()],
    ]


def validate(atlas: Atlas, samples: Path | None, *, table: bool) -> bool:
    all_cases, *others = compare(atlas, samples)
    all_cases.report(table)
    for g in others:
        g.report()
    return not all_cases.misses


def replay(atlas: Atlas) -> None:
    atlas.replay()
    whole, *groups = compare(atlas)
    whole.report()
    if whole.misses != 720 or {
        g.profile: g.misses for g in groups if "/" in g.profile
    } != {
        "stock/cross": 256,
        "stock/within": 0,
        "scalar/cross": 252,
        "scalar/within": 212,
    }:
        raise ValueError("frozen banks-v1 errors did not reproduce")
