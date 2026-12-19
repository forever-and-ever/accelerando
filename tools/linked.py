"""Read a linked function and its label offsets using GNU binutils."""

import re
from dataclasses import dataclass, field
from pathlib import Path
from struct import iter_unpack
from subprocess import check_output


@dataclass(frozen=True, slots=True)
class Image:
    text: bytes
    symbols: dict[str, int]
    sizes: dict[str, int]
    vma: int = 0
    marks: dict[str, bytes] = field(default_factory=dict)

    @classmethod
    def read(cls, path: Path, *, machine: int = 62) -> Image:
        data = path.read_bytes()
        if (
            data[:7] != b"\x7fELF\x02\x01\x01"
            or int.from_bytes(data[18:20], "little") != machine
        ):
            raise ValueError(
                f"{path}: expected a little-endian ELF64 for machine {machine}"
            )
        # In an object, several sections can start at zero. Symbol values
        # alone do not identify bytes: require the .text section index too.
        table = check_output(["readelf", "-SWs", path.resolve()], text=True)
        sections = re.findall(
            r"^\s*\[\s*(\d+)\] \.text +PROGBITS +(\w+) +(\w+) +(\w+) +\w+ +\w*X\w* ",
            table,
            re.MULTILINE,
        )
        if len(sections) != 1:
            raise ValueError(f"{path}: expected one executable .text section")
        index, *fields = sections[0]
        vma, offset, size = (int(field, 16) for field in fields)
        body = data[offset : offset + size]
        if len(body) != size:
            raise ValueError(f"{path}: truncated .text")
        if data[16:18] == b"\x01\x00" and re.search(
            rf"\] \S+ +RELA? +.*? +\d+ +{index} +\d+ *$", table, re.MULTILINE
        ):
            raise ValueError(f"{path}: .text has relocations; supply a linked ELF")
        symbols: dict[str, int] = {}
        sizes: dict[str, int] = {}
        ambiguous: set[str] = set()
        for address, length, symbol in re.findall(
            rf"^ *\d+: +([0-9a-f]+) +(\d+|0x[0-9a-f]+) +(?:FUNC|NOTYPE) +\w+ +\w+ +{index} +(\w+)$",
            table,
            re.MULTILINE,
        ):
            pos, n = int(address, 16) - vma, int(length, 0)
            if symbol in symbols and (symbols[symbol], sizes.get(symbol, 0)) != (
                pos,
                n,
            ):
                ambiguous.add(symbol)
            symbols[symbol] = pos
            if n:
                sizes[symbol] = n
        for name in ambiguous:
            symbols.pop(name)
            sizes.pop(name, None)
        marks: dict[str, bytes] = {}
        for name, pos_hex, length_hex in re.findall(
            r"^\s*\[\s*\d+\] \.accelerando\.(\w+) +PROGBITS +\w+ +(\w+) +(\w+) ",
            table,
            re.MULTILINE,
        ):
            pos, count = int(pos_hex, 16), int(length_hex, 16)
            if name in marks or count % 16 or pos + count > len(data):
                raise ValueError(f"{path}: malformed inline table: {name}")
            marks[name] = data[pos : pos + count]
        return cls(body, symbols, sizes, vma, marks)

    def inline(self, name: str) -> tuple[bytes, int]:
        """Require one byte sequence at every live site and no unmarked copies."""
        ranges = list(iter_unpack("<QQ", self.marks.get(name, b"")))
        sites = [(a - self.vma, b - self.vma) for a, b in ranges if b >= self.vma]
        if not sites:
            raise ValueError(f"{name}: no live inline region")
        first, last = sites[0]
        code = self.text[first:last]
        for lo, hi in sites:
            if not 0 <= lo < hi <= len(self.text) or self.text[lo:hi] != code:
                raise ValueError(
                    f"{name}: inconsistent inline bytes at {lo + self.vma:#x}"
                )
        # With --gc-sections a discarded input section has address
        # zero. LLD leaves just the two section-relative offsets.
        if any(b < self.vma and b - a not in (0, len(code)) for a, b in ranges):
            raise ValueError(f"{name}: invalid discarded region")
        if len(set(sites)) != len(sites) or self.text.count(code) != len(sites):
            raise ValueError(f"{name}: duplicate or unmarked inline region")
        return code, len(sites)

    def function(self, name: str) -> bytes:
        if name not in self.sizes:
            raise ValueError(
                f"missing sized .text symbol: {name} (use an unstripped ELF)"
            )
        start = self.symbols[name]
        end = start + self.sizes[name]
        if not 0 <= start < end <= len(self.text):
            raise ValueError(f"{name}: outside .text")
        return self.text[start:end]

    def offset(self, name: str, label: str) -> int:
        if label not in self.symbols:
            raise ValueError(f"missing region label: {label}")
        pos = self.symbols[label] - self.symbols[name]
        if not 0 <= pos <= self.sizes[name]:
            raise ValueError(f"{label}: outside {name}")
        return pos
