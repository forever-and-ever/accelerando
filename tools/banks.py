"""Address discrimination. No data dependence from loads to stores."""

from collections.abc import Iterator
from itertools import product

type Transfer = tuple[str, int, int]


def emit(t: Transfer, i: int) -> str:
    op, base, off = t
    x = 4 + 2 * (i % 6)
    asm = {
        "P": f"ldp x{x}, x{x + 1}",
        "X": f"ldr x{x}",
        "Q": f"ldr q{i % 8}",
        "S": "stp x16, x17",
        "T": "str q16",
    }
    return f"{asm[op]}, [x{base}, #{off}]"


def probes() -> Iterator[tuple[str, int, list[str]]]:
    for op in "XPQST":
        base = int(op not in "ST")
        for stride in (
            0,
            16,
            32,
            48,
            64,
            80,
            96,
            112,
            128,
            144,
            160,
            192,
            256,
            384,
            512,
            1024,
        ):
            if op in "PS" and 3 * stride > 504:
                continue
            body = [emit((op, base, i % 4 * stride), i) for i in range(32)]
            yield f"step_{op}_{stride}", 32, body

    for op in "XPQT":
        for delta in range(0, 257, 16):
            base = int(op != "T")
            for b in [1, 2] if base else [0]:
                body = [
                    emit((op, b if i % 2 else base, i % 2 * delta), i)
                    for i in range(32)
                ]
                yield f"two_{op}_{b}_{delta}", 16, body

    for word in ("QQ", "PP", "XX", "QT", "PS", "XS", "QQT", "PPS", "XXS", "PQT", "QPS"):
        for stride in (32, 64, 128):
            for second, third in product(
                (0, 16, 32, 64), (0, 16, 32, 64) if len(word) == 3 else (0,)
            ):
                body = []
                for i in range(12):
                    for j, op in enumerate(word):
                        base = 0 if op in "ST" else j + 1
                        off = i % 4 * stride + (0, second, third)[j]
                        body.append(emit((op, base, off), len(body)))
                yield f"mix_{word}_{stride}_{second}_{third}", 12, body


def wide_group(
    n: int,
    step: int,
    word: str,
    width: int,
    pair: bool,
    order: str,
    shift: int,
    dest: int,
    store_pair: bool | None = None,
    first: int = 0,
) -> list[str]:
    def next_group(i: int) -> list[str]:
        lines = []
        g = step * i
        writes = pair if store_pair is None else store_pair
        registers = (0, 4, 16) if i % 2 else (0, 20, 24)

        def bank(b: int, j: int) -> str:
            return f"q{registers[b] + j}"

        def mem(base: int, j: int) -> str:
            offset = g + (dest, first, shift)[base] + j * 16
            loc = f"[x{base}, #{offset}]"
            reg = bank(base, j)
            if pair if base else writes:
                op = "ldp" if base else "stp"
                return f"{op} {reg}, {bank(base, j + 1)}, {loc}"
            op = "ldr" if base else "str"
            return f"{op} {reg}, {loc}"

        takes = [b for b, ch in enumerate("DAB") if b and (ch in word or word == "xor")]
        chunks = range(0, width, 2 if pair else 1)
        if order == "weave":
            lines.extend(mem(b, j) for j in chunks for b in takes)
        else:
            lines.extend(mem(b, j) for b in takes for j in chunks)
        if word == "xor":
            for j in range(width):
                a, b = (bank(base, j).replace("q", "v") for base in (1, 2))
                lines.append(f"eor v{j}.16b, {a}.16b, {b}.16b")
        if "D" in word or word == "xor":
            lines.extend(mem(0, j) for j in range(0, width, 2 if writes else 1))
        return lines

    return [line for i in range(n) for line in next_group(i)]


def runs() -> Iterator[tuple[str, int, list[str]]]:
    for width in (1, 2, 4):
        for word in ("A", "D", "AB", "AD", "ABD", "xor"):
            for step in (max(32, width * 16), 128):
                for n in (2, 3, 4, 6, 8, 12, 16, 24):
                    for pair in (
                        (False, True)
                        if width == 2 and step * (n - 1) <= 960
                        else (False,)
                    ):
                        how = "p" if pair else "s"
                        asm = wide_group(n, step, word, width, pair, "plain", 0, 0)
                        yield f"span_{width}_{word}_{how}_{step}_{n}", n, asm
    for step in (32, 128):
        for how in ("p", "s", "weave"):
            for n in (4, 8):
                for shift, dest in (
                    (16, 0),
                    (32, 0),
                    (64, 0),
                    (0, 16),
                    (0, 32),
                    (0, 64),
                    (32, 64),
                    (64, 32),
                    (64, 64),
                    (0, 0),
                ):
                    if how != "weave" and not shift and not dest:
                        continue
                    name = f"offset_{how}_{step}_{n}_{shift}_{dest}"
                    yield (
                        name,
                        n,
                        wide_group(n, step, "xor", 2, how == "p", how, shift, dest),
                    )


def paired() -> Iterator[tuple[str, int, list[str]]]:
    for step in (32, 128):
        for word in ("ABD", "xor"):
            for loads, stores in product((False, True), repeat=2):
                for shift, dest in product((0, 32, 64, 96), repeat=2):
                    label = (
                        f"duo_{step}_{word}_{int(loads)}{int(stores)}_{shift}_{dest}"
                    )
                    yield (
                        label,
                        8,
                        wide_group(
                            8, step, word, 2, loads, "plain", shift, dest, stores
                        ),
                    )


def rotate() -> Iterator[tuple[str, int, list[str]]]:
    positions = (
        (0, 0),
        (0, 1),
        (1, 1),
        (1, 7),
        (0, 2),
        (1, 4),
        (2, 2),
        (2, 3),
        (2, 4),
        (3, 6),
        (5, 7),
        (6, 2),
    )
    for i, j in positions:
        for rot in (0, 1, 2, 3):
            for pair in (False, True):
                for n in (6, 8):
                    left = 16 * ((rot + i) % 8)
                    right = 16 * ((rot + j) % 8)
                    name = f"rot_{i}_{j}_{rot}_{int(pair)}_{n}"
                    yield (
                        name,
                        n,
                        wide_group(
                            n, 128, "xor", 2, True, "plain", right, 16 * rot, pair, left
                        ),
                    )
