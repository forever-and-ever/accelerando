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
    def read(cls, path: Path) -> Image:
        headers = check_output(["objdump", "-h", path], text=True)
        text = next(
            row.split() for row in headers.splitlines() if row.split()[1:2] == [".text"]
        )
        size, vma, offset = (int(text[i], 16) for i in (2, 3, 5))
        body = path.read_bytes()[offset : offset + size]
        if len(body) != size:
            raise ValueError(f"{path}: truncated .text")
        table = check_output(["nm", "-S", path], text=True)
        symbols: dict[str, int] = {}
        sizes: dict[str, int] = {}
        for address, length, symbol in re.findall(
            r"^([0-9a-f]+) (?:([0-9a-f]+) )?[tT] (\w+)$", table, re.MULTILINE
        ):
            symbols[symbol] = int(address, 16) - vma
            if length:
                sizes[symbol] = int(length, 16)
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
