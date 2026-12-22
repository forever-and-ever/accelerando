"""Run the Lean timing admission test over raw caller bytes."""

import json
from collections.abc import Iterable
from dataclasses import dataclass
from pathlib import Path

import utf8proof
from gate import lean

SOURCE = utf8proof.HERE / "Gauge.lean"


@dataclass(frozen=True, slots=True)
class Point:
    rate: int
    peak: int
    lines: int
    room: int

    @property
    def fill(self) -> int:
        return 32 * self.rate + self.peak + 245


@dataclass(frozen=True, slots=True)
class Frontier:
    size: int
    narrow: list[Point]
    wide: list[Point]

    def lines(self, offset: int) -> int:
        return (offset + self.size + 63) // 64

    def rates(self, offset: int) -> list[Point]:
        return self.wide if offset % 32 else self.narrow

    def first(self, offset: int, room: int) -> Point | None:
        return next(
            (
                p
                for p in self.rates(offset)
                if p.room <= room and p.lines <= self.lines(offset)
            ),
            None,
        )


def frontier(raw: str) -> Frontier:
    size, (narrow, wide) = json.loads(raw)

    def points(rows, minimum):
        return [
            Point(k, b, q, w)
            for k, (b, (q, w)) in zip(range(2, 22), rows, strict=True)
            if k >= minimum
        ]

    return Frontier(size, points(narrow, 2), points(wide, 3))


def compute(files: Iterable[Path]) -> list[Frontier]:
    paths = [p.resolve(strict=True) for p in files]
    rows = lean("--run", SOURCE, *paths).splitlines()
    data = []
    for path, row in zip(paths, rows, strict=True):
        curve = frontier(row)
        if curve.size != path.stat().st_size:
            raise ValueError("inconsistent input size")
        data.append(curve)
    return data


def report(file: Path, offset: int, room: int, *, table: bool) -> bool:
    if offset not in range(64) or room <= 0:
        raise ValueError(
            "expected a byte offset in 0..63 and a positive number of lines"
        )
    if not file.is_file() or not 512 <= file.stat().st_size < 32 << 20:
        raise ValueError("expected a file of 512 bytes up to but excluding 32 MiB")
    raw = file.read_bytes()
    try:
        raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise ValueError(f"invalid UTF-8 at byte {exc.start}") from exc
    (curve,) = compute([file])
    if file.read_bytes() != raw:
        raise ValueError("input changed during scan")
    q = curve.lines(offset)
    best = curve.first(offset, room)
    print(f"Buffered AVX2 · {q} input lines · offset {offset} · {room} resident lines")
    if table:
        print("ticks/line  peak debt  min input lines  min resident lines")
        for p in curve.rates(offset):
            print(f"{p.rate:10} {p.peak:10} {p.lines:16} {p.room:19}")
    if best is None:
        print("No qualifying rate in 2…21 ticks/line.")
        return False
    print(f"First qualifying spacing: {best.rate} ticks/line · peak debt {best.peak}")
    print(
        f"Repeated valid slices: {best.rate * q} model ticks each + {best.fill} and initial transit once"
    )
    return True
