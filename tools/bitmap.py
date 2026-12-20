"""Link AAPCS64 functions and build the four-copy V3 measurement loops."""

from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path
from struct import iter_unpack
from subprocess import run
from tempfile import TemporaryDirectory

from arm import PROBE_FLAGS
from gate import BULK, ROOT
from linked import Image
from rate import LAB

SOURCE = ROOT / "kernels/bitset"
CODE = [SOURCE / "xor256.S", LAB / "stock.S"]
KERNELS = ("scalar", "split", "mixed", "neon", "stock")
COPIES = 4
type Layout = tuple[tuple[int, int, int], ...]
DENSE = tuple((i, i, i) for i in range(COPIES))
LAYOUTS: dict[str, Layout] = {
    "dense": DENSE,
    "spread": tuple((4 * i, 4 * i, 4 * i) for i in range(COPIES)),
    "rotate": ((9, 0, 2), (4, 1, 6), (11, 4, 9), (6, 5, 13)),
    "alias": tuple((i, 12 + i, 8 + i) for i in range(COPIES)),
}


@dataclass(frozen=True, slots=True)
class Case:
    name: str
    slots: Layout
    setup: list[str]
    body: list[str]
    counter: str = "x15"
    restore: tuple[str, ...] = ()
    called: int = 0

    @property
    def retired(self) -> int:
        return len(self.body) + 2 + self.called

    def asm(self) -> str:
        return "\n".join(
            [
                ".p2align 6",
                f".global {self.name}",
                f".type {self.name}, %function",
                f"{self.name}:",
                *self.setup,
                "1:",
                *self.body,
                f"subs {self.counter}, {self.counter}, #1",
                "b.ne 1b",
                *self.restore,
                "ret",
                f".size {self.name}, .-{self.name}",
                "",
            ]
        )


def displace(word: int, slots: tuple[int, int, int]) -> int:
    """Generate a proposal. Lean decodes each final .text copy independently."""
    if word & 0xFFC00000 in {0xA9400000, 0xA9000000, 0xAD400000, 0xAD000000}:
        field = 15
    elif word & 0xFFC00000 in {0xF9400000, 0xF9000000, 0x3DC00000, 0x3D800000}:
        field = 10
    else:
        return word
    scale = 16 if word & (1 << 26) else 8
    return word + ((32 * slots[(word >> 5) & 31] // scale) << field)


def cases(name: str, code: bytes) -> Iterator[Case]:
    words = [w for (w,) in iter_unpack("<I", code[:-4])]
    setup = ["mov x15, x3"]
    for placement, layout in LAYOUTS.items():
        block = [f".inst {displace(w, slots):#x}" for slots in layout for w in words]
        yield Case(f"{placement}_{name}", layout, setup, block)

    # Diagnostic boundaries: true direct calls and closed dependency chains.
    prologue = [
        "stp x29, x30, [sp,#-48]!",
        "stp x19, x20, [sp,#16]",
        "stp x21, x22, [sp,#32]",
        *[f"mov x{19 + j}, x{j}" for j in range(4)],
    ]
    epilogue = (
        "ldp x21, x22, [sp,#32]",
        "ldp x19, x20, [sp,#16]",
        "ldp x29, x30, [sp],#48",
    )
    calls = []
    for i in range(COPIES):
        calls.extend(f"add x{j}, x{19 + j}, #{32 * i}" for j in range(3))
        calls.append(f"bl xor256_{name}")
    yield Case(
        f"caller_{name}",
        DENSE,
        prologue,
        calls,
        "x22",
        epilogue,
        COPIES * (len(words) + 1),
    )
    for tag, dst in (("coupled", "x2"), ("one", "x17")):
        closed = [
            *[f".inst {w:#x}" for w in words],
            "ldp x12, x13, [x0]",
            "ldp x14, x16, [x0,#16]",
            "eor x1, x12, x14",
            f"eor {dst}, x13, x16",
        ]
        yield Case(f"{tag}_{name}", ((0, 0, 0),) * COPIES, setup, closed * COPIES)


def functions(path: Path) -> dict[str, bytes]:
    image = Image.read(path, machine=183)
    return {k: image.function(f"xor256_{k}") for k in KERNELS}


def suite(tmp: Path) -> list[Case]:
    path = tmp / "xor256"
    run(
        [*BULK, "clang", *PROBE_FLAGS, "-Wl,-e,xor256_scalar", *CODE, "-o", path],
        check=True,
    )
    return [c for k, b in functions(path).items() for c in cases(k, b)]


def worker(output: Path) -> list[Case]:
    with TemporaryDirectory() as td:
        tmp = Path(td)
        batch = suite(tmp)
        (tmp / "cases.h").write_text(
            "".join(f"CASE({c.name}, {COPIES}, {c.retired})\n" for c in batch)
        )
        (tmp / "moves.h").write_text(
            "".join(
                "{" + ",".join(f"{{{d},{l},{r}}}" for d, l, r in c.slots) + "},\n"
                for c in batch
            )
        )
        code = tmp / "suite.S"
        code.write_text(".text\n" + "\n".join(c.asm() for c in batch))
        run(
            [
                *BULK,
                "clang",
                *PROBE_FLAGS,
                "-DOUTPUT",
                "-I",
                tmp,
                "-I",
                SOURCE,
                LAB / "driver.c",
                *CODE,
                code,
                "-o",
                output,
            ],
            check=True,
        )
        return batch
