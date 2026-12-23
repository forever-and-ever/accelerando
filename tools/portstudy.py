"""Replay the sealed nine-launch transfer without refitting to a test arm."""

from fractions import Fraction
from pathlib import Path

import breach
import crucible
import portbench as port
import transfer
from clockwork import digest, executable
from forgestudy import RATIO, TIMING, error
from gate import check_axioms, lean
from widen import PAIRS

SYMBOLS = tuple(c.symbol for c in port.FALX)
PROOFS = (
    "ISA.Cursor.countdown",
    "Joint.Dilation.capacity",
    "Joint.Dilation.periodic",
    "Joint.Dilation.conserved",
    "Joint.Saturated.lift",
    "Joint.Saturated.excludes",
    "Joint.Scoreboard.Refrain.composed",
    "Ribbon.transfer",
    "Falx.executed",
    "Falx.correct",
    "Falx.stamps",
    "Falx.checked",
    "Falx.base",
    "Falx.Fabric.fits",
    "Falx.Fabric.charged",
    "Falx.admitted",
    "Falx.mandatory",
    "Falx.optimal",
    *(f"Falx.linked_{n}" for n in SYMBOLS),
)


def certify(tmp: Path, bodies: dict[str, bytes]) -> None:
    proof = [
        "import Accelerando.Results.Falx.Optimal",
        "namespace Accelerando.Falx",
        "set_option maxRecDepth 16384",
        "set_option maxHeartbeats 22000000",
    ]
    for c in port.FALX:
        n = c.symbol
        mode = c.pair.mode
        k = c.g.bit_length() - 1
        proof.extend(
            [
                f"def {n} : List Nat := {list(bodies[n])}",
                f"theorem linked_{n} (x : Widen.Slice) (l : AArch64.Scalable.Length)",
                f"    (f : Fabric l) (t : Nat) (m : x.mode = {mode})",
                f"    (fit : Fit x l {k} t) : Certificate x f {k} t {n} := by",
                f"  rw [show {n} = program {mode} {k} by decide +kernel,← m]",
                "  exact optimal x f fit",
            ]
        )
    proof.extend(f"#print axioms Accelerando.{key}" for key in PROOFS)
    proof.append("end Accelerando.Falx")
    source = tmp / "Falx.lean"
    source.write_text("\n".join(proof) + "\n")
    check_axioms(lean(source).splitlines(), PROOFS)


def score(
    h: transfer.Server, run: transfer.Calibration, anchor: transfer.Calibration
) -> tuple[int, ...]:
    def errors(prediction: dict[str, Fraction]) -> tuple[int, int]:
        timing = sum(error(run.times[n], t) > TIMING for n, t in prediction.items())
        ratios = 0
        for k in crucible.STRIPS:
            a, b = k.symbol("p"), k.symbol("s")
            ratios += (
                error(run.times[b] / run.times[a], prediction[b] / prediction[a])
                > RATIO
            )
        return timing, ratios

    frozen = errors({c.symbol: Fraction(c.model()) for c in port.SCORED})
    transferred = errors({c.symbol: c.port(anchor) for c in port.SCORED})

    def beats(a: str, b: str) -> bool:
        return all(10 * s[b] >= 11 * s[a] for s in (run.times, run.wall))

    wins = controls = 0
    for p in PAIRS:
        a, b = f"falx_3_{p.tag}", f"strip_p8_{p.tag}"
        if h.generation != 3:
            a, b = b, a

        wins += beats(a, b)
        controls += all(
            beats(a, n) for n in (f"clang_{p.tag}", f"fixed_{p.tag}", p.symbol)
        )
    return *frozen, *transferred, wins, controls


def replay(tmp: Path, strips: crucible.Seal) -> None:
    root = tmp / "ports"
    root.mkdir()
    binary = root / "worker"
    port.build(root, binary)
    elf = executable(binary)
    bodies = {c.symbol: elf.function(c.symbol) for c in port.SCORED}
    if any(bodies[n] != b for n, b in strips.bodies.items()):
        raise ValueError("port worker changed a certified low-width strip")
    worker = port.audit(bodies)
    breach.audit()
    certify(root, bodies)
    seen = set()
    print(
        "Transfer · >1.20× time / >1.04× ratio for frozen and calibrated clocks · wins vs rival / all controls"
    )
    for h in transfer.HOSTS:
        anchor = h.calibration()
        for suffix in "abc":
            tag = f"port{h.generation + 4}-{suffix}"
            path = transfer.DATA / (tag + ".tsv.gz")
            h.audit(path, worker)
            run = transfer.read(path, port.ROSTER, repeat=port.CALLS)
            if run.frequency != h.hz or run.length != h.vl or run.count_error >= 1:
                raise ValueError(
                    f"{path}: wrong timer, vector length or instruction count"
                )
            stamp = digest(transfer.contents(path))
            if stamp in seen:
                raise ValueError(f"{tag}: duplicate launch")
            seen.add(stamp)
            result = score(h, run, anchor)
            if result[4] != len(PAIRS) or not result[0] or result[5] == len(PAIRS):
                raise ValueError(
                    f"{tag}: expected order wins but price and control misses"
                )
            print(tag, *result)
