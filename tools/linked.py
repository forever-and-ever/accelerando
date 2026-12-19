"""Read a linked function and its label offsets using GNU binutils."""

import re
from dataclasses import dataclass
from pathlib import Path
from subprocess import check_output


@dataclass(frozen=True, slots=True)
class Image:
    text: bytes
    symbols: dict[str, int]
    sizes: dict[str, int]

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
        return cls(body, symbols, sizes)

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
