# Replay the layout experiment

On the build host:

```sh
bin/accelerando probe hot-mask --target neoverse-v3 worker
bin/accelerando certify hot-mask --elf worker
```

Run `./worker > trial.tsv` on a single pinned Linux AArch64 CPU with user
cycles and instructions available. Copy the TSV back to the build host.

```sh
bin/accelerando validate hot-mask --samples trial.tsv --table
```

Exit status 1 with a table means the interval prediction failed its
1.2× test. Omit `--samples` to use the [published data](../../evidence/hot).
Read columns after ns as gross user cycles per call.

[hotbench.py](../../tools/hotbench.py) links the [selector](../../kernels/dense/hot.S),
a version with only four branch targets changed, the four arms at
line-aligned entries and six compiler controls. It checks all the linked
bytes and the destinations of the callers' direct branches. The mask
[driver, counter protocol and five C loops](../dense) are shared with
the fixed-order experiment. `shuffle` uses [this caller](shuffle.S);
its first iteration uses the same pointers as the fixed caller, including
in the driver's one-call alias checks.

Regenerate the sixth control with Clang 23.1.7:

```sh
clang --target=aarch64-linux-gnu -mcpu=neoverse-v3 -O3 -ffreestanding \
  -fno-builtin -fno-stack-protector -nostdlib -c calibration/hot/columns.c -o columns.o
PYTHONPATH=tools uv run --locked python -c \
  'import hotbench as h; print(h.translation(h.Path("columns.o")), end="")' |
  diff - calibration/hot/clang23.tsv
```
