# XOR service curve

Build a fixed Linux AArch64 measurement worker:

```sh
bin/accelerando probe xor4096 --target neoverse-v3 worker
bin/accelerando certify xor4096 --elf worker
bin/accelerando certify mask --bytes 512 --elf worker
```

Run `./worker > trial.tsv` on one pinned thread with user-mode
cycles and retired instructions available. On the verifier run
`bin/accelerando validate xor4096 --samples trial.tsv --table`.
A score over 1.20× returns status 1.

[Scoring protocol](../../semantics.md#wide-caller-experiment).
`04r3` means A and B start 0 and 4 sectors past D modulo eight,
and D starts at sector 3. Sectors are 16 bytes. The driver checks
the whole ring before timing, including the second block selected
by the dependent caller. The chain and rotation loops differ by
one instruction: load the last output word or increment the offset.

[Clang bodies](clang23.tsv) are entry-to-return bytes, in hex.
Rebuild with Clang 23.1.7 from the repository root:

```sh
clang --target=aarch64-linux-gnu -mcpu=neoverse-v3 -O3 -ffreestanding \
  -fno-builtin -fno-stack-protector -nostdlib -c calibration/tandem/control.c -o control.o
PYTHONPATH=tools uv run --locked python -c '
from pathlib import Path
from linked import Image
image = Image.read(Path("control.o"), machine=183)
for name in ("plain", "unrolled"):
    print(name, image.function(name).hex(), sep="\t")
' | diff - calibration/tandem/clang23.tsv
```
