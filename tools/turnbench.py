"""Change one load at a time. Generate an untuned prediction set independently of the solver."""

import json
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from random import Random

import turn
import wordbench as bench
from callers import Body
from clockwork import digest
from gate import ROOT, lean

CONTROL = turn.LAB / "clang23.tsv"
COHORT = turn.DATA / "cohort.json"
PRIME = "accelerando_prime"
ABLATIONS = ("delete", "nop", "mov", "first", "last")
PLACEBOS = ("another", "zero")
CONTROLS = (*ABLATIONS, *bench.CONTROLS)
METHODS = (*(f"accelerando_{k}" for k in turn.POINTS), *CONTROLS, *PLACEBOS)
CLOCKS = (turn.ROTOR, turn.DIRECT, "relay-v1", "triad-v1")
type Forecast = dict[str, list[int]]


def controls(op: str, seal: turn.Seal) -> list[Body]:
    prime = seal.bodies[turn.symbol("prime", op)].code
    live = prime[:28] + prime[32:]
    marker = prime[28:32]
    trim = seal.bodies[turn.symbol("trim2", op)].code
    if marker != bytes.fromhex("110040f9") or trim[:40] != live[:40]:
        raise ValueError(
            "the eighth instruction must reread word zero into X17; Trim2 must preserve all live loads"
        )
    variants = {
        "delete": live,
        "nop": prime[:28] + bytes.fromhex("1f2003d5") + prime[32:],
        "mov": prime[:28] + bytes.fromhex("f1031faa") + prime[32:],
        "first": marker + live,
        "last": live[:40] + marker + live[40:],
        "another": prime[:28]
        + (0xF9400011 + 9 * 1024).to_bytes(4, "little")
        + prime[32:],
        "zero": prime[:28] + bytes.fromhex("1f0040f9") + prime[32:],
    }
    return [Body(f"{m}_{op}14", body) for m, body in variants.items()]


def fold(rng: Random, n: int, pairs: int, random_tree: bool) -> tuple[bytes, bytes]:
    """Use the same addresses and reduction tree for both operations."""
    loads = [(i, 2) for i in range(0, 2 * pairs, 2)] + [
        (i, 1) for i in range(2 * pairs, n)
    ]
    rng.shuffle(loads)
    words = []
    dst = 1
    for row, width in loads:
        if width == 2:
            words.append(0xA9400000 + (row << 15) + ((dst + 1) << 10) + dst)
        else:
            words.append(0xF9400000 + (row << 10) + dst)
        dst += width
    tree = []
    nodes = list(range(1, n + 1))
    while len(nodes) > 1:
        i = rng.randrange(len(nodes) - 1) if random_tree else 0
        a, b = nodes[i : i + 2]
        tree.append((b << 16) + (a << 5) + (0 if len(nodes) == 2 else a))
        del nodes[i : i + 2]
        nodes.append(a)

    def encode(op: int) -> bytes:
        return b"".join(
            x.to_bytes(4, "little")
            for x in [*words, *(op + v for v in tree), 0xD65F03C0]
        )

    return encode(0x8B000000), encode(0xCA000000)


def blind() -> dict[bench.Case, Body]:
    rng = Random(982173)
    cases = {}
    for n in (8, 10, 12, 13, 14, 15, 16):
        for pairs in range(n // 2 + 1):
            for policy in ("queue", "shuffle"):
                code = fold(rng, n, pairs, policy == "shuffle")
                for op, data in zip(bench.OPS, code, strict=True):
                    c = bench.Case(op, n, 0, False, f"{policy}{pairs}")
                    cases[c] = Body(c.symbol, data)
    return cases


def predictions(tmp: Path, candidates: dict[bench.Case, Body]) -> dict[str, Forecast]:
    commands = [
        "import Accelerando.Results.Turn.Receipt",
        "open Accelerando.Turn",
        "set_option maxRecDepth 16384",
    ]
    keys = list(candidates)
    for start in range(0, len(keys), 16):
        items = [
            f"forecast .{c.op} {c.words} {list(candidates[c].code)}"
            for c in keys[start : start + 16]
        ]
        commands.append(
            "#eval IO.println (Lean.toJson [" + ",".join(items) + "]).compress"
        )
    src = tmp / "Predict.lean"
    src.write_text("\n".join(commands) + "\n")
    values = (item for row in lean(src).splitlines() for item in json.loads(row))
    result = {}
    for c, f in zip(candidates, values, strict=True):
        if not f or set(f) != set(CLOCKS) or any(not f[m] for m in CLOCKS):
            raise ValueError(f"{c.symbol}: no complete schedule")
        result[c.name] = f
    return result


@dataclass(frozen=True, slots=True)
class Panel:
    bodies: dict[str, Body]
    cells: list[bench.Case]
    blind: dict[str, Forecast]

    def manifest(self, tmp: Path) -> tuple[Path, dict[str, object]]:
        worker = tmp / "turn-worker"
        bench.build(tmp, worker, self.bodies, cells=self.cells, source=turn.SOURCE)
        identity = bench.identity(worker, self.bodies, cells=self.cells)
        identity["controls"] = {
            str(file.relative_to(ROOT)): digest(file.read_bytes())
            for file in (CONTROL, turn.LAB / "control.c", bench.LAB / "control.c")
        }
        identity["blind"] = self.blind
        return worker, identity

    def worker(self, tmp: Path) -> Path:
        path, record = self.manifest(tmp)
        if record != json.loads(COHORT.read_text()):
            raise ValueError("Turn worker or blind predictions changed")
        return path


def panel(tmp: Path, seal: turn.Seal) -> Panel:
    primary = [
        bench.Case(op, 14, offset, free, method)
        for free in (False, True)
        for offset, op, method in product(
            range(0, 64 if free else 72, 8), bench.OPS, METHODS
        )
    ]
    candidates = blind()
    bodies = {
        **seal.bodies,
        **bench.controls(CONTROL),
        **{b.name: b for op in bench.OPS for b in controls(op, seal)},
        **{b.name: b for b in candidates.values()},
    }
    return Panel(bodies, primary + list(candidates), predictions(tmp, candidates))
