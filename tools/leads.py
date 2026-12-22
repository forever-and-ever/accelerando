"""Try to beat the validator by changing only its hint lead or issue pressure."""

import json
from collections.abc import Callable
from hashlib import sha256
from pathlib import Path
from statistics import median

import column
import gears
import utf8proof as proof

DELAYS = {
    "twin": gears.Delay(),
    "eight": gears.Delay(8),
    "twelve": gears.Delay(12),
    "sixteen": gears.Delay(16),
    "twenty": gears.Delay(20),
    "pad": gears.Delay(nops=48),
    "four": gears.Delay(4),
    "long": gears.Delay(24),
}
STATES = gears.TRAIN + gears.TEST


def inputs() -> dict[str, object]:
    return {
        "gear": gears.inputs(),
        "driver": sha256(Path(__file__).read_bytes()).hexdigest(),
        "harness": sha256((proof.HERE / "leads.c").read_bytes()).hexdigest(),
    }


def locked() -> None:
    if inputs() != json.loads((gears.DATA / "leads.json").read_text())["plan"]:
        raise ValueError("lead challengers changed after freeze")


def roster() -> str:
    return "\n".join(
        [
            "extern reader gear_dual;",
            *(f"extern reader {x}_brake;" for x in DELAYS),
            "static const struct arm sweep[]={",
            '{"gear",gear_dual,pair},',
            '{"base",accelerando_utf8_brake,brake},',
            '{"single",accelerando_utf8,single},',
            *(f'{{"{x}",{x}_brake,brake}},' for x in DELAYS),
            "};",
            "static const size_t width=sizeof sweep/sizeof *sweep;",
            "",
        ]
    )


def build(tmp: Path, out: Path, code: bytes) -> None:
    head = (proof.CURRENT / "avx2.S").read_text()
    tail = (proof.CURRENT / "brake.S").read_text()
    (tmp / "gears.inc").write_text(roster())
    probe = tmp / "gear.S"
    probe.write_text(gears.Delay().wire(column.sensor(head, tail, brake=True)))
    sources = [proof.HERE / "column.c", probe]
    body = ".intel_syntax noprefix\n" + (head + tail).replace(proof.RAW, "pad_one")
    for name, delay in DELAYS.items():
        path = tmp / (name + ".S")
        path.write_text(delay.wire(body).replace(delay.symbol, name))
        sources.append(path)
    image = proof.assemble(tmp, out, code, "leads.c", tuple(sources))
    for name in DELAYS:
        base = image.symbols[name] - 256
        if (base + image.vma) % 64 or image.text[base : base + 1362] != code[:1362]:
            raise ValueError(f"modified dispatch: {name}")
    if image.function("twin_brake") != image.function(proof.BRAKE):
        raise ValueError("expected a byte-identical twin")


def challengers(state: int) -> tuple[str, ...]:
    return tuple(DELAYS) if state >= len(gears.TRAIN) else tuple(DELAYS)[:-2]


Matrix = dict[tuple[int, int, str], dict[int, int]]


def parse(text: str, state: int) -> Matrix:
    first, header, *records = text.splitlines()
    tag, actual, *cpus = first.split("\t")
    placement = {int(p.split(":")[1]) for p in cpus}
    if (
        tag != "state"
        or int(actual) != state
        or len(placement) != len(cpus)
        or len(cpus) != 1 + STATES[state][0]
    ):
        raise ValueError("wrong lead intervention")
    if header.split() != [
        "round",
        "huge",
        "bytes",
        "kib",
        "short_kib",
        "arm",
        "four",
        "before",
        "after",
        "peer1",
        "peer2",
        "elapsed",
        "cycles",
        "instructions",
        "ns",
    ]:
        raise ValueError("wrong lead header")
    hosts = [(0, gears.CACHE), *((h, n) for h in (0, 1) for n in gears.LONG)]
    data: Matrix = {
        (h, n, a): {}
        for h, n in hosts
        for a in ("base", "single", "gear", *challengers(state))
    }
    loads = [0, 0]
    for row in records:
        r, h, n, kib, short, arm, f, b, a, l, y, t, c, i, w = row.split("\t")
        slot = data[int(h), int(n), arm]
        if (
            int(r) in slot
            or min(int(w), int(i), int(c)) <= 0
            or int(t) < int(w)
            or int(n) != gears.CACHE
            and min(int(f), int(b), int(a)) <= 0
            or not int(h)
            and (int(kib) or int(short))
        ):
            raise ValueError(f"bad lead observation {row}")
        slot[int(r)] = int(w)
        loads[0] += int(l)
        loads[1] += int(y)
    if sum(x > 0 for x in loads) != STATES[state][0] or any(
        s.keys() != set(range(11)) for s in data.values()
    ):
        raise ValueError("incomplete lead experiment")
    return data


def ratio(data: Matrix, h: int, n: int, reference: str, arm: str) -> float:
    lhs = data[h, n, reference]
    rhs = data[h, n, arm]
    return median(lhs[r] / rhs[r] for r in lhs)


def validate(
    read: Callable[[str], str], path: Path | None = None, *, table: bool = False
) -> bool:
    locked()
    states = {
        f"lead{series}{i}": i for series in ("a", "b") for i in range(len(STATES))
    }
    data = {}
    if path:
        filenames = path.read_text().split("state\t")[1:]
        for (key, i), blob in zip(states.items(), filenames, strict=True):
            data[key] = parse("state\t" + blob, i)
    else:
        data = {key: parse(read(key), i) for key, i in states.items()}
    passed = True
    print("Validator lead · worst/best wall ratios vs 28 · replicated >1.10× cells")
    if table:
        print("state huge bytes arm base-a twin-a base-b twin-b")
    for arm in (*DELAYS, "single"):
        gains = []
        wins = []
        for i in range(len(STATES)):
            if arm not in challengers(i) and arm != "single":
                continue
            for h in (0, 1):
                for n in gears.LONG:
                    paired = [
                        ratio(data[f"lead{s}{i}"], h, n, control, arm)
                        for s in ("a", "b")
                        for control in ("base", "twin")
                    ]
                    if table:
                        print(i, h, n, arm, *(f"{x:.4f}" for x in paired))
                    gains.extend(paired)
                    if min(paired) > 1.10:
                        wins.append(i)
        passed &= not wins
        print(
            f"{arm}: {min(gains):.3f}…{max(gains):.3f}× · idle {wins.count(0)}/4 · loaded {len(wins) - wins.count(0)}/{len(gains) // 4 - 4}"
        )
    return passed
