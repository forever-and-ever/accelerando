# Dense bitmap caller

On the build host:

```sh
bin/accelerando probe mask --target neoverse-v3 worker
bin/accelerando certify mask --elf worker
```

Run `./worker > trial.tsv` on one pinned Linux AArch64 thread with
user cycle and retired-instruction events available. The worker is
a static executable. It needs no network, account or input files.
Replay on the build host:

```sh
bin/accelerando validate mask --samples trial.tsv --table
```

Exit status 1 with a table means the prediction test failed. The
[scoring rules](../../semantics.md#dense-caller-experiment) also specify
separate speed comparisons. The worker rejects wrong output before
measuring. It writes rows in case order; use `start` in ns to recover
execution order.

## Controls

Each entry in [clang23.tsv](clang23.tsv) is one function name and its
A64 bytes in hex. The worker links those bytes unchanged. Regenerate
the table from the repository root with Clang 23.1.7:

```sh
clang --target=aarch64-linux-gnu -mcpu=neoverse-v3 -O3 -ffreestanding \
  -fno-builtin -fno-stack-protector -nostdlib -c calibration/dense/control.c -o control.o
PYTHONPATH=tools uv run --locked python -c \
  'import maskbench as m; print(m.translation(m.Path("control.o")), end="")' |
  diff - calibration/dense/clang23.tsv
```

Only the C destination is restricted. `plain` walks bytes, `words`
walks 64-bit integers. `by8` and `by16` request loop interleaving;
`twice` also requests twofold unrolling. The same assembly caller
invokes every implementation by a direct BL. The [cohort](../../evidence/dense/cohort.json)
records both caller templates with that displacement zeroed. Replay
checks the real displacement against the linked symbol.

The arrays begin on page boundaries, 64 MiB apart. The offset tuple
is destination, left, right in bytes. The hot caller rewrites the same
destination. `inplace1`, `inplace2` and `inplace3` use it as left,
right or both sources. `span16` and `span8192` advance all three
pointers by 8,192 bytes per call before wrapping. `pulse` records
short batches with a 64-call warm-up before each.
