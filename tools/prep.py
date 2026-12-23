"""Certify a dav1d prep64 function or replay its matched trials."""

from argparse import Namespace
from pathlib import Path

import prepbench as bench
import prepstudy as study
from clockwork import digest, executable, matches
from gate import ROOT, check_axioms, lean

PROOFS = (
    "AArch64.Shove.decode_word",
    "Prep.Kernel.machine",
    "Prep.optimal",
    "Prep.certify",
    "Prep.unrolled",
    "Prep.unavoidable",
    "Prep.lower",
    "Prep.excludes",
    "Prep.scattered",
    "Prep.Pipeline.causal",
    "Prep.Pipeline.bounded",
    "Prep.response",
    "Prep.Tract.rich",
    "Prep.Tract.frame",
    "Prep.Forge.enter",
    "Prep.Forge.lower",
    "Prep.Pipeline.hot",
    "Prep.Pipeline.nominalRate",
    "Prep.certifyBoth",
    "Prep.accounted",
    "Prep.Form.erase",
    "Prep.Form.bloat",
    "Prep.Form.nominalReceipt",
    "Prep.Form.drag",
    "Prep.Form.outrun",
    "Prep.sameBill",
    "Prep.counts",
    "Prep.dimensions",
    "Prep.split_blind",
    "Prep.mismatch",
    "Prep.Comparison.noMonotone",
    "Prep.Padding.linked",
    "Prep.Padding.correct",
    "Prep.Padding.swept",
    "Prep.Padding.deleted",
    "Prep.Padding.unused",
    "Prep.paddedMiss",
)


def totals(pairs: list[study.Pair], expected: int) -> str:
    if len(pairs) != expected or any(a.calls != b.calls for a, b in pairs):
        raise ValueError(f"expected {expected} equal-window comparisons")
    return ",\n".join(f"⟨{a.cycles},{b.cycles},{a.ns},{b.ns}⟩" for a, b in pairs)


def inspect(tmp: Path, body: bytes, *, full: bool = False) -> dict[str, list[str]]:
    facts = [
        "import Accelerando.Results.Prep.Receipt",
        "namespace Accelerando.Prep",
        "open AArch64.Shove",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 3000000",
        f"theorem elf (t : Tract) : Receipt t {list(body)} := certifyBoth t",
    ]
    proofs = (*PROOFS, "Prep.elf")
    if full:
        _, arms = bench.teeth(tmp)
        if arms[0] != body:
            raise ValueError("wrong reference in all-mask ELF")
        controls = tmp / "prep-controls"
        bench.assemble(controls, controls=True)
        image = executable(controls)
        for name, i in (
            (bench.SYMBOL, 0),
            ("first", 1),
            ("odd", 85),
            ("even", 170),
            ("split", 255),
        ):
            if image.function(name) != arms[i]:
                raise ValueError(f"wrong store mask for {name}")
        for n in (1, 4, 8):
            code = image.function(f"group{n}")
            facts.append(
                f"example : bytes (kernel {n} 0).image = {list(code)} := by decide +kernel"
            )
        check_swap(tmp, arms)
        for i, code in enumerate(arms):
            facts.append(
                f"example : bytes (kernel 2 {i}).image = {list(code)} := by decide +kernel"
            )
        cut = check_cut(tmp, arms)
        for i, form in enumerate(("original", "before", "after")):
            j = bench.CUTS.index(form) * len(bench.MASKS) + bench.MASKS.index(0xC6)
            facts.append(
                f"example : Padding.cut {i} = {list(cut[j])} := by decide +kernel"
            )
        facts.extend(
            [
                f"def observed : List Comparison := [{totals(study.replay(), 256)}]",
                "theorem crossover : ∀ c ∈ observed, c.gap := by decide +kernel",
                f"def insertions : List Comparison := [{totals(study.padding(), 12)}]",
                "theorem inversions : ∀ c ∈ insertions, c.inversion := by decide +kernel",
            ]
        )
        proofs = (*proofs, "Prep.crossover", "Prep.inversions")
    facts.extend(f"#print axioms Accelerando.{key}" for key in proofs)
    facts.append("end Accelerando.Prep")
    source = tmp / "PrepELF.lean"
    source.write_text("\n".join(facts) + "\n")
    return check_axioms(lean(source).splitlines(), proofs)


def check_cut(tmp: Path, arms: list[bytes]) -> list[bytes]:
    """Check identity to the sweep and the exact detached-store mutation."""
    path, forms = bench.cut(tmp)
    img = executable(path)
    if forms[-2:] != [arms[0x55], arms[0xC6]]:
        raise ValueError("cut anchors differ from the crossover")
    for name in (*bench.CUTS, "anchor"):
        for mask in bench.MASKS[1:3] if name == "anchor" else bench.MASKS:
            if (img.vma + img.symbols[f"{name}_{mask:02x}"]) % 64:
                raise ValueError("misaligned cut function")
    for i, mask in enumerate(bench.MASKS):
        code = forms[i]
        if code[4:] != arms[mask] or code[:4] != forms[0][:4]:
            raise ValueError("cut changed more than the preamble")
        if forms[i + len(bench.MASKS)] != detach(code):
            raise ValueError("detaching the shifts changed more than store registers")
    return forms


def detach(code: bytes) -> bytes:
    out = bytearray(code)
    for pos in range(0, len(code), 4):
        word = int.from_bytes(code[pos : pos + 4], "little")
        if word & 0xFFC00000 == 0x3D800000:  # STR Q2 or Q3
            word += 2
        elif word & 0xFFC00000 == 0xAD000000:  # STP Q2, Q3
            word += 2 + (2 << 10)
        out[pos : pos + 4] = word.to_bytes(4, "little")
    return bytes(out)


def check_swap(tmp: Path, arms: list[bytes]) -> None:
    """The two static ELFs differ only in the 32 crossed text slots."""
    stripped = []
    for direction in (False, True):
        elf, forms = bench.teeth(tmp, direction)
        img = executable(elf)
        text = bytearray(img.text)
        for i, code in enumerate(forms):
            start = img.symbols[f"site_{i}"]
            if (start + img.vma) % 64 != 4 * (i // 2) or code != arms[
                bench.split(i, direction)
            ]:
                raise ValueError(f"slot {i}: unexpected placement or body")
            text[start : start + len(code)] = bytes(len(code))
        stripped.append((img.vma, img.symbols, text))
    if stripped[0] != stripped[1]:
        raise ValueError("text or addresses changed outside the swapped slots")


def certify(tmp: Path, elf: Path | None = None) -> dict[str, object]:
    body = bench.assemble(tmp / "prep")
    symbols = {
        bench.SYMBOL: {"hex": body.hex(), "size": len(body), "sha256": digest(body)}
    }
    if elf:
        matches(elf, symbols, (bench.SYMBOL,))
    return {
        "symbol": bench.SYMBOL,
        "symbols": symbols,
        "abi": "Linux AAPCS64, little-endian Advanced SIMD, NEP clear, BTI landing pad not required",
        "scope": "function",
        "contract": "Accelerando.Prep.contract",
        "contract_sha256": digest((ROOT / "semantics.md").read_bytes()),
        "case": "dav1d 1.5.3 unscaled 8-bit mct, 64x64, mx=my=0, stride>=64, disjoint aligned temporary",
        "objective": "Worst-case sustained ticks per independent call, inputs ready at zero",
        "cast-v1": {
            "ticks": 256,
            "drain": 9,
            "admission": "Prep.Accounts",
            "certificate": "Prep.optimal",
        },
        "kiln-v1": {
            "work": 2304,
            "refill": 8,
            "burst": 8,
            "ticks": 288,
            "admission": "Prep.Forge.Paid on the hostile path",
            "certificate": "Prep.certifyBoth",
        },
        "assumptions": [
            "A64 execution and projection of arbitrary competitors to the stated accounting rules",
            "Independent operands, no cross-call advice or data reuse, hot timing model",
        ],
        "axioms": inspect(tmp, body),
    }


def probe(tmp: Path, args: Namespace) -> Path:
    if args.cohort == "cut":
        return bench.cut(tmp)[0]
    if args.cohort in ("panel", "pressure"):
        return bench.worker(
            tmp,
            args.dav1d,
            bench.assemble(tmp / "prep"),
            pressure=args.cohort == "pressure",
        )
    cross = None if args.cohort == "teeth" else args.cohort == "reverse"
    return bench.teeth(tmp, cross)[0]


def replay(tmp: Path) -> None:
    inspect(tmp, bench.assemble(tmp / "prep"), full=True)
    if (ROOT / "site/data/prep.csv").read_text() != study.download():
        raise ValueError("prep.csv does not match the recorded windows")
    print(
        "prep64 · AAPCS64 · 256 masks · 128 alignment pairs · 128 address pairs · 12 inversions"
    )
