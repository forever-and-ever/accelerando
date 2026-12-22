"""Store-only ceilings and real mixed-path widening controls."""

import json
from dataclasses import dataclass
from pathlib import Path
from subprocess import run

from arm import PROBE_FLAGS
from clockwork import digest, executable
from crucible import SOURCE
from forge import DATA, HERE, SHARED
from gate import BULK

CONTROL = ("strip_p8_u32_64", "strip_p8_u8_64", "strip_s1_u8_16", "strip_p1_u8_16")
CALLS = 131072
HEAD = (
    "ldr q0,[x0]",
    "ldr x3,[x0]",
    "mov v1.16b,v0.16b",
    "mov v2.16b,v0.16b",
    "mov v3.16b,v0.16b",
)


@dataclass(frozen=True, slots=True)
class Probe:
    name: str
    body: tuple[str, ...] = ()
    skew: int = 0
    kind: str = "fill"

    def calls(self) -> int:
        match self.kind:
            case "fill":
                return 32768
            case "zero":
                return 8192
            case _:
                return CALLS

    def render(self) -> str:
        if not self.body:
            return ""
        return "\n".join(
            (
                ".p2align 6",
                f".global {self.name}",
                f".type {self.name},%function",
                f"{self.name}:",
                *self.body,
                "ret",
                f".size {self.name}, .-{self.name}",
            )
        )


def fill(pattern: str) -> tuple[str, ...]:
    """Each letter emits one or two sectors. Use a centered pair base."""
    size = 16 * (len(pattern) + pattern.count("p") + pattern.count("n"))
    if 8192 % size or size > 1024:
        raise ValueError("invalid body")
    body = [*HEAD, f"add x4,x2,#{size // 2}", "1:"]
    off = 0
    for ch in pattern:
        step = 16
        pair = f"[x4,#{off - size // 2}]"
        match ch:
            case "x":
                body.append(f"stp x3,x3,{pair}")
            case "d":
                body.append(f"stp d0,d1,{pair}")
            case "p" | "n":
                op = "stp" if ch == "p" else "stnp"
                body.append(f"{op} q0,q1,{pair}")
                step = 32
            case "s":
                body.append(f"str q0,[x2,#{off}]")
            case "r" | "f":
                reg = "x3" if ch == "r" else "d0"
                body += [f"str {reg},[x2,#{off + j}]" for j in (0, 8)]
            case _:
                raise ValueError(ch)
        off += step
    if "s" in pattern or "r" in pattern or "f" in pattern:
        body.append(f"add x2,x2,#{size}")
    if set(pattern) & set("xdnp"):
        body.append(f"add x4,x4,#{size}")
    return (*body, f"subs x1,x1,#{size}", "b.ne 1b")


def mix(q: int, units: int, style: str) -> str:
    """Vary payload split independently of vector store encoding."""
    vector = ["p", "ss", "n"][int(style)]
    return "".join(
        vector if (i + 1) * q // units > i * q // units else "xx" for i in range(units)
    )


def structures(how: int, streams: int) -> tuple[str, ...]:
    n = abs(how)
    regs = "{" + ",".join(f"v{i}.16b" for i in range(n)) + "}"
    size = 8192 // streams
    step = n * 16
    body = [
        *HEAD,
        "mov x4,x2",
        *(f"add x{i + 4},x{i + 3},#{size}" for i in range(1, streams)),
        "1:",
    ]
    op = how if how > 0 else 1
    for j in range(16):
        body.append(f"st{op} {regs},[x{4 + j % streams}],#{step}")
    return (*body, f"subs x1,x1,#{step * 16}", "b.ne 1b")


def predicated(op: str) -> tuple[str, ...]:
    return (
        *HEAD,
        "ptrue p0.b",
        "add x2,x2,#128",
        "1:",
        *(f"{op} {{z0.b}},p0,[x2,#{i},mul vl]" for i in range(-8, 8)),
        "add x2,x2,#256",
        "subs x1,x1,#256",
        "b.ne 1b",
    )


def hybrid(pairs: int, split: bool, depth: int) -> tuple[str, ...]:
    """W-register writes zero the high word. Vary the balance vs SVE."""
    shift = depth * 64
    code = [
        "ptrue p0.d",
        *(f"mov x{i + 10},#{2 * i}" for i in range(1, 8)),
        f"add x2,x2,#{shift}",
        "1:",
    ]
    for group in range(depth):
        for k in range(4):
            i = 2 * k
            off = group * 128 + i * 16 - shift
            if k < pairs:
                for j in (i, i + 1):
                    tail = f",x{10 + j},lsl #2" if j else ""
                    code.append(f"ld1w {{z{j}.d}},p0/z,[x0{tail}]")
                if split:
                    code += [
                        f"stur q{j},[x2,#{off + 16 * (j - i)}]" for j in (i, i + 1)
                    ]
                else:
                    code.append(f"stp q{i},q{i + 1},[x2,#{off}]")
            else:
                for j in range(2):
                    code.append(f"ldp w{3 + 2 * j},w{4 + 2 * j},[x0,#{8 * (i + j)}]")
                for j in range(2):
                    code.append(f"stp x{3 + 2 * j},x{4 + 2 * j},[x2,#{off + 16 * j}]")
        code.append("add x0,x0,#64")
    return (*code, f"add x2,x2,#{128 * depth}", f"subs x1,x1,#{16 * depth}", "b.ne 1b")


def zero() -> tuple[str, ...]:
    return (
        "1:",
        "dc zva,x2",
        *(f"ldrb w{j + 3},[x0,#{j}]" for j in range(8)),
        *(f"strb w{j + 3},[x2,#{j * 8}]" for j in range(8)),
        "add x2,x2,#64",
        "add x0,x0,#8",
        "subs x1,x1,#8",
        "b.ne 1b",
    )


def panel() -> list[Probe]:
    items = []
    for ch in "xdnpsrf":
        for n in (8, 32):
            for offset in (0, 1):
                items.append(Probe(f"fixed_{ch}_{n}_{offset}", fill(ch * n), offset))
    for n in (4, 16):
        for q in range(1, n):
            for style in "012":
                pattern = mix(q, n, style)
                items.append(Probe(f"mixed_{n}_{q}_{style}", fill(pattern)))
    for op in (1, 2, 4, -2, -4):
        for streams in (1, 4):
            label = f"interleave{op}" if op > 0 else f"span{-op}"
            items.append(Probe(f"{label}_{streams}", structures(op, streams)))
    for op in ("st1b", "stnt1b"):
        items.append(Probe(op + "_z", predicated(op)))
    items.append(Probe(CONTROL[0], kind="wide"))
    items.append(Probe(CONTROL[1], kind="octet"))
    items.append(Probe("clear", zero(), kind="zero"))
    for n in (1, 2, 4, 8):
        for p in range(5):
            items.append(Probe(f"arms_{n}_{p}", hybrid(p, False, n), kind="wide"))
            if n <= 4 and p:
                items.append(Probe(f"apart_{n}_{p}", hybrid(p, True, n), kind="wide"))
    return items


def battery() -> tuple[str, str]:
    items = panel()
    rules = sorted({x.name for x in items} | set(CONTROL))
    if len({x.name for x in items}) != len(items):
        raise ValueError("duplicate arm")
    table = "\n".join(
        [
            *(f"extern transform {n};" for n in rules),
            "static const struct trial panel[]={",
            *(f'{{"{x.name}",{x.name},{x.kind},{x.skew},{x.calls()}}},' for x in items),
            "};",
            "",
        ]
    )
    text = "\n".join(
        [
            ".text",
            ".arch armv9-a",
            *(x.render() for x in items),
            '.section .note.GNU-stack,"",%progbits',
            "",
        ]
    )
    return table, text


def build(tmp: Path, target: Path) -> None:
    table, asm = battery()
    (tmp / "battery.h").write_text(table)
    (tmp / "stores.S").write_text(asm)
    (tmp / "full.S").write_text(".set TOURNAMENT,1\n" + SOURCE.read_text())
    run(
        [
            *BULK,
            "clang",
            *PROBE_FLAGS,
            "-mcpu=neoverse-v3",
            "-I",
            tmp,
            "-I",
            SHARED,
            HERE / "ceiling.c",
            HERE / "relay.S",
            tmp / "stores.S",
            tmp / "full.S",
            "-o",
            target,
        ],
        check=True,
    )


def manifest(worker: str, used: dict[str, str]) -> dict[str, object]:
    table, asm = battery()
    return {
        "inputs": {
            p.name: digest(p.read_bytes())
            for p in (
                SHARED / "counters.h",
                HERE / "ceiling.c",
                HERE / "relay.S",
                SOURCE,
            )
        },
        "table": digest(table.encode()),
        "asm": digest(asm.encode()),
        "worker": worker,
        "linked": used,
    }


def inspect(target: Path) -> dict[str, object]:
    image = executable(target)
    return manifest(
        digest(target.read_bytes()), {k: digest(image.function(k)) for k in CONTROL}
    )


def probe(tmp: Path, target: Path) -> None:
    build(tmp, target)
    if inspect(target) != json.loads((DATA / "battery.json").read_text()):
        raise ValueError("changed store battery worker")
