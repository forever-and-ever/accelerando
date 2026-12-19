# Neoverse V3 · hot-v1

[Receipt](raid5.json) · [Frozen predictions](baseline.tsv) · [Protocol](../../semantics.md#neoverse-v3-validation)

**8 of 11 misses** on [Graviton5](graviton5.tsv). `single64` had the
largest error, 1.4757×. `rebuild` took 461.34 cycles against 342 predicted.
See the [calibrated models](../aarch64/) for the follow-up experiments.

The [worker](../../calibration/raid5/aarch64/probe.c) is a static Linux
AArch64 ELF. The CLI cross-links it with Clang and LLD, checks the
witness against Lean, then decodes all eleven functions with the same
Lean decoder. The hashes in `baseline.tsv` cover the complete functions,
including `ret`. Each run identifies the cohort by the SHA-256 of
`baseline.tsv`. The receipt and model prices exclude `ret`.
The pilot executable was built at `19f5db7`. Its whole-ELF digest is
in [runs.json](../aarch64/runs.json) under `g5-v1`. Replay checks the
kernel and control bytes independently of the surrounding caller.

```sh
bin/accelerando probe raid5 --target neoverse-v3 --cohort v1 ./worker
qemu-aarch64 ./worker        # optional functional check, no timing
```

For a single-vCPU Graviton5 worker, use a Linux `c9g.medium`. Copy
the ELF to the guest, verify the printed SHA-256 there, then run:

```sh
./worker measure > run.tsv
```

Retrieve the TSV and terminate the guest. Back in the checkout:

```sh
bin/accelerando validate raid5 --target neoverse-v3 --model hot-v1 --samples run.tsv --table
```

## Protocol

The worker compares all outputs against bytewise XOR and checks input
preservation on 64 stripes before measurement. It requires a single CPU
in its affinity mask and checks the CPU after each batch. Each of 27
rounds rotates the starting kernel. Each batch warms 500 calls, then
records 10,000 calls on five contiguous aligned pages. Use the median
of batch totals divided by 10,000. Controls vary unroll, operand width,
instruction order, pointer increments and a loop-carried XOR dependency.

`ns` is elapsed CLOCK_MONOTONIC_RAW time. `cycles` counts user-mode
hardware CPU cycles on this thread. `enabled` and `running` are perf
time deltas in ns. A failed open records its errno and zero counters.
If any batch lacks cycles or has unequal enabled and running times,
the whole launch is unscored. No nominal-clock conversion. Validation
exits nonzero for unscored runs and for any factor above 1.2.
