"""Price complete pattern functions and test a fixed information budget."""

import json
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from subprocess import run
from typing import Any

import braid
import transfer
from arm import PROBE_FLAGS
from braid import CASES, COUNTS, DATA, GAPS, KEYS, Pattern
from clockwork import digest, executable
from contract import rules
from gate import BULK, ROOT, check_axioms, lean
from transfer import CALLS, HOSTS, Calibration, Server

MODEL = "accelerando/aarch64/braid-v1"
DEPTHS = {h.instance: h.depth for h in HOSTS}
PAIRS = tuple((k, r, *braid.twins(k, r)) for k in COUNTS for r in GAPS)
PROOFS = (
    "Braid.distinct",
    "Braid.correct",
    "Braid.fragments",
    "Braid.all",
    "Braid.pure",
    "Braid.unique",
    "Braid.lower",
    "Braid.online",
    "Braid.exactPlan",
    "Braid.impossible",
    "Braid.Challenge.regret",
    "StoreMode.stationary",
    "Afterglow.compact",
    "Afterglow.range",
    "Afterglow.spectrum",
    "Afterglow.tension",
    "Inventory.Order.exchange",
    "Braid.twins",
    "Braid.readback",
    "Braid.blind",
    "Braid.atlas",
    "Braid.spectrum",
    "Braid.equivalence",
    "Validation.chord",
    "Validation.incompatible",
    "Validation.fibre",
)
CEILING = Fraction(6, 5)
STRESS = Fraction(11, 10)


def stencil(p: Pattern, r: int) -> str:
    motif = "p" + "s" * r
    start = "s" * r + motif
    if not p.word.startswith(start):
        raise ValueError(f"{p.name}: missing common prefix")
    return p.word[len(start) :].replace(motif, "p")


def bind(
    tmp: Path, cases: tuple[Pattern, ...], bodies: dict[str, bytes], *, panel: bool
) -> dict[str, Any]:
    """Replay the universal statements, then their executable projections.
    No measurement, Python parser or native evaluator is a Lean proof."""
    pairs = PAIRS if panel else ()
    masks = []
    depths = list(DEPTHS.values())
    for _, r, u, v in pairs:
        a, b = stencil(u, r), stencil(v, r)
        if (
            Counter(a) != Counter(b)
            or braid.limit(bodies[u.name], bodies[v.name], 3 * r + 3) != 3 * r + 2
        ):
            raise ValueError(f"{u.name}: window certificate changed")
        masks.extend([f'twin {r} "{s}"' for s in (a, b)])
    source = tmp / "Braid.lean"
    source.write_text(
        "\n".join(
            [
                "import Accelerando.Results.Braid.Receipt",
                "open Accelerando.Braid Lean",
                *(f"#print axioms Accelerando.{t}" for t in PROOFS),
                f"#eval IO.println (toJson ([{','.join(masks)}] : List Json)).compress",
                *(
                    f'#eval IO.println (card {depths} "{p.word}").compress'
                    for p in cases
                ),
            ]
        )
        + "\n"
    )
    lines = lean(source).splitlines()
    facts = check_axioms(lines[: len(PROOFS)], PROOFS)
    if json.loads(lines[len(PROOFS)]) != [
        p.word for _, _, u, v in pairs for p in (u, v)
    ]:
        raise ValueError("Lean and linked window words differ")
    symbols = {}
    for p, line in zip(cases, lines[len(PROOFS) + 1 :], strict=True):
        spec = json.loads(line)
        code = b"".join(i.to_bytes(4, "little") for i in spec.pop("words"))
        n = len(p.word)
        packed = Pattern(p.name, "".join(sorted(p.word)))
        if (
            code != bodies[p.name]
            or spec["instructions"] + 4 != p.retired(16)
            or spec["cycles"] != [p.price(h) for h in depths]
            or spec["packed"] != [packed.price(h) for h in depths]
        ):
            raise ValueError(f"{p.name}: byte, instruction or price mismatch")
        symbols[p.name] = {
            "word": p.word,
            "sha256": digest(code),
            "size": len(code),
            "optimal": len(set(p.word)) == 1,
            "floor": n,
            **spec,
        }
    return {
        "model": MODEL,
        "scope": "function",
        "abi": "Linux / AAPCS64 base PCS",
        "rules": rules("Pattern function", "AAPCS64"),
        "contract_sha256": digest((ROOT / "semantics.md").read_bytes()),
        "contract": "Accelerando.Braid.contract",
        "competitors": "Accelerando.Braid.Rival: arbitrary computation, one charged write per changed 16-byte sector",
        "exact": "Accelerando.Braid.all: minimum periodic interval for each trace",
        "optimality": "Accelerando.Braid.pure: both pure traces attain N against all accounted rivals",
        "order": "Accelerando.Afterglow.compact: pack P before S, simultaneous minimum for this multiset at all H",
        "time": "Sustained independent calls. N cells + cyclic sum min(gap,H) over P-to-P gaps.",
        "depths": DEPTHS,
        "cycle_order": list(DEPTHS),
        "symbols": symbols,
        "axioms": facts,
    }


def parse(name: str, code: bytes) -> Pattern:
    """Try only the simple three-fragment grammar. Compare to Lean separately."""
    tokens = (
        ("p", bytes.fromhex("000400ad00800091")),
        ("s", bytes.fromhex("0000803d0104803d00800091")),
    )
    i = 0
    word = []
    while i < len(code) - 4:
        for cell, token in tokens:
            if code.startswith(token, i):
                i += len(token)
                word.append(cell)
                break
        else:
            raise ValueError(f"{name}: unrecognized cell at byte {i}")
    if code[i:] != bytes.fromhex("c0035fd6"):
        raise ValueError(f"{name}: expected RET")
    return Pattern(name, "".join(word))


@dataclass(frozen=True, slots=True)
class Seal:
    result: dict[str, Any]
    worker: Path | None = None

    def report(self) -> None:
        symbols = self.result["symbols"]
        print(
            f"{MODEL} · {len(symbols)} byte-checked functions · independent-call intervals"
        )
        print("                         ticks:   c7g   c8g   c9g   universal floor")
        names = (
            (
                "pairs",
                "singles",
                *(p.name for k, r in KEYS.values() for p in braid.twins(k, r)),
            )
            if self.worker
            else symbols
        )
        for k in names:
            x = symbols[k]
            print(
                f"{k:<33}"
                + "".join(f"{a:>6}" for a in x["cycles"])
                + f"{x['floor']:>11}"
            )
        if self.result.get("external"):
            print("Linked:", ", ".join(self.result["external"]))


def certify(tmp: Path, elf: Path | None = None, panel: str | None = None) -> Seal:
    if panel and elf is not None:
        code = executable(elf).function(panel)
        result = bind(tmp, (parse(panel, code),), {panel: code}, panel=False)
        result["external"] = [panel]
        return Seal(result)
    worker = tmp / "braid"
    bodies = braid.build(tmp, worker)
    frozen = json.loads((DATA / "freeze.json").read_bytes())
    if (
        frozen != braid.forecast(bodies, frozen["sha256"])
        or len(set(bodies.values())) != 161
    ):
        raise ValueError("Braid inputs, depths, prices or linked functions changed")
    result = bind(tmp, CASES, bodies, panel=True)
    if elf is not None:
        image = executable(elf)
        found = [k for k in bodies if k in image.symbols]
        if not found or any(image.function(k) != bodies[k] for k in found):
            raise ValueError(
                "expected unchanged Braid panel functions or specify --panel SYMBOL"
            )
        result["external"] = found
    result["recorded_worker"] = frozen["sha256"]
    result["rebuilt_worker"] = digest(worker.read_bytes())
    return Seal(result, worker)


def emit(tmp: Path, word: str, dest: Path) -> Seal:
    n = len(word)
    name = f"fill{32 * n}"
    cases = (Pattern(name, "p" * n),)
    if word != "p" * n:
        cases += (
            Pattern(name + "_source", word),
            Pattern(name + "_packed", "".join(sorted(word))),
        )
    source = tmp / "fill.S"
    source.write_text(
        f"// Linux AAPCS64. X0: {32 * n} writable bytes, 16-byte aligned. V0:V1: repeating 32 bytes.\n"
        + braid.assembly(cases)
    )
    binary = tmp / "fill"
    run(
        [*BULK, "clang", *PROBE_FLAGS, f"-Wl,-e,{name}", source, "-o", binary],
        check=True,
    )
    image = executable(binary)
    bodies = {p.name: image.function(p.name) for p in cases}
    result = bind(tmp, cases, bodies, panel=False)
    with dest.open("xb") as out:
        out.write(source.read_bytes())
    return Seal(result)


@dataclass(frozen=True, slots=True)
class Trial:
    host: Server
    name: str
    run: Calibration

    def error(self, p: Pattern) -> Fraction:
        actual = self.run.times[p.name]
        predicted = p.price(self.host.depth)
        return max(actual / predicted, predicted / actual)

    def misses(self, limit: Fraction) -> set[str]:
        return {p.name for p in CASES if self.error(p) > limit}

    def contrast(self, u: Pattern, v: Pattern) -> Fraction:
        return self.run.times[v.name] / self.run.times[u.name]

    def rejected(self) -> int:
        return sum(self.contrast(a, b) > CEILING**2 for _, _, a, b in PAIRS)

    def primary(self) -> tuple[Pattern, Pattern]:
        return braid.twins(*KEYS[self.host.generation])

    def separated(self) -> bool:
        return self.contrast(*self.primary()) > CEILING**2

    def passed(self) -> bool:
        return not self.misses(STRESS) and self.separated()

    def report(self, *, table: bool = False) -> None:
        a, b = self.primary()
        t = self.run.times
        print(
            f"{self.name} · timing >1.20× {len(self.misses(CEILING))}/161 · >1.10× {len(self.misses(STRESS))}/161 · worst {max(map(self.error, CASES)):.4f}× · "
            f"{a.name}/{b.name} {t[a.name]:.3f} → {t[b.name]:.3f} ({self.contrast(a, b):.4f}×) · "
            f">1.44× {self.rejected()}/54 · primary {'pass' if self.separated() else 'miss'}"
        )
        if table:
            print("function\tticks\tcycles\tfactor")
            for p in CASES:
                print(
                    f"{p.name}\t{p.price(self.host.depth)}\t{t[p.name]:.4f}\t{self.error(p):.5f}"
                )


def compare(instance: str | None = None, path: Path | None = None) -> list[Trial]:
    trials = []
    seen = set()
    lock = json.loads((DATA / "freeze.json").read_bytes())
    for h in HOSTS:
        if instance and instance != h.instance:
            continue
        for job in "abc" if path is None else "x":
            tag = f"braid{h.generation + 4}-{job}"
            record = path or DATA / (tag + ".tsv.gz")
            if path is None:
                h.audit(record, lock["sha256"])
            trial = transfer.read(record, braid.ROSTER)
            if trial.frequency != h.hz or trial.length != h.vl or trial.count_error > 1:
                raise ValueError(
                    f"{tag}: wrong timer, vector length or instruction count"
                )
            stamp = digest(transfer.contents(record))
            if stamp in seen:
                raise ValueError(f"{tag}: duplicate launch")
            seen.add(stamp)
            trials.append(Trial(h, tag, trial))
    if not trials:
        raise ValueError("no matching Graviton measurement")
    return trials


def invoice(run: Calibration, keys: tuple[str, ...]) -> list[int]:
    return [int(run.times[k] * CALLS) for k in keys]


def replay(tmp: Path) -> list[Trial]:
    certify(tmp)
    lock = json.loads((transfer.DATA / "mix.json").read_bytes())
    if transfer.inputs() != lock["inputs"]:
        raise ValueError("calibration matrix changed")
    statements = []
    names = []
    for h in HOSTS:
        h.calibration(True)
        x, y, z = invoice(h.calibration(), ("z040_8", "z013_8", "z004_8"))
        name = f"Validation.anchor{h.generation}"
        names.append(name)
        statements.extend(
            [
                f"theorem Accelerando.{name} (d a m b : Nat) (den : 0 < d)",
                f"    (l : Fits 6 5 a ({x}*d)) (c : Fits 6 5 m ({y}*d)) (r : Fits 6 5 b ({z}*d)) :",
                f"    ¬ 4*m ≤ a+3*b+4*{60 * CALLS}*d :=",
                f"  fun ok => (show ¬ 4*{y}*(5*5) ≤ ({x}+3*{z})*(6*6)+4*{60 * CALLS}*(6*5) by decide +kernel) (chord den l c r ok)",
            ]
        )
    trials = compare()
    for t, stress, wins in zip(
        trials,
        (0, 0, 0, 23, 1, 17, 0, 0, 0),
        (16, 16, 16, 14, 29, 19, 32, 32, 32),
        strict=True,
    ):
        if (
            t.misses(CEILING)
            or len(t.misses(STRESS)) != stress
            or wins != t.rejected()
            or t.separated() != (t.name != "braid8-a")
        ):
            raise ValueError(f"{t.name}: window challenge changed")
        a, b = invoice(t.run, tuple(p.name for p in t.primary()))
        n = "Validation." + t.name.replace("-", "_")
        names.append(n)
        if t.separated():
            statements.extend(
                [
                    f"theorem Accelerando.{n} {{d : Nat}} (den : 0 < d) (v : Nat) :",
                    f"    ¬ (Fits 6 5 v (d*{a}) ∧ Fits 6 5 v (d*{b})) :=",
                    "  incompatible (by decide +kernel) den v",
                ]
            )
        else:
            statements.append(
                f"theorem Accelerando.{n} : 25*{b} ≤ 36*{a} := by decide +kernel"
            )
    source = tmp / "Collisions.lean"
    source.write_text(
        "\n".join(
            [
                "import Accelerando.Validation.Chord",
                "open Accelerando.Validation",
                *statements,
                *(f"#print axioms Accelerando.{n}" for n in names),
            ]
        )
        + "\n"
    )
    check_axioms(lean(source).splitlines(), tuple(names))
    return trials
