# Dependent word folds

Build with Lean, Clang and LLD:

```sh
bin/accelerando probe fold --target neoverse-v3 worker
bin/accelerando certify fold --elf worker
```

Run `./worker > sample.tsv` on Linux AArch64 with one allowed CPU and
access to user-mode cycle and instruction counters. On the verifier:

```sh
bin/accelerando validate fold --samples sample.tsv --table
```

[Scoring protocol](../../semantics.md#fold-caller-experiment).
Offsets are bytes. In the mixed ring the table uses 64 as the label for
a varying offset. The fixed split control is the fall-through arm of
the corresponding certified function. The pair control loads every
word with LDP. Both include RET.

`clang23.tsv` contains entry-through-return hex. Recreate with
Clang 23.1.7 (including the scalar controls with both vectorizers off):

```sh
PYTHONPATH=tools uv run --locked python -c '
from pathlib import Path
from tempfile import TemporaryDirectory
from wordbench import compiler
with TemporaryDirectory() as d:
    print(compiler(Path(d)), end="")
' | diff - calibration/fold/clang23.tsv
```
