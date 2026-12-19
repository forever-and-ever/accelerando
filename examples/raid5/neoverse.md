# RAID-5 · Neoverse V2 and V3

[Kernel](../../kernels/raid5/aarch64/rebuild256.S) · [Proof](../../Accelerando/Results/Raid5/Rendezvous.lean) · [Receipt](../../evidence/aarch64/rendezvous.json) · [Measurements](../../evidence/aarch64/)

The [388-byte function](../../evidence/aarch64/function.json) and
384-byte inline region have separate certificates. Both minima coincide
on each clock. [The function proof](../../Accelerando/Results/Raid5/ArmCall.lean)
includes the return through X30 with no additional memory read.
Measurements include the caller loop. The archived error tests still
score region forecasts.

| Target | Worst-case model optimum | Final two launch medians, cycles/call |
|---|---:|---:|
| Neoverse V3 hot-v4 · Graviton5 | 436 | 422.92, 420.75 |
| Neoverse V2 hot-v3 · Graviton4 | 544 | 530.96, 534.76 |

## Replacement contract

```c
#include "rebuild256.h"
rebuild256(out, a, b, c, d);
```

Compile the kernel and use its [header](../../kernels/raid5/aarch64/rebuild256.h)
on little-endian Linux AAPCS64 with Advanced SIMD. Supply five disjoint
4,096-byte regions, each aligned to 4,096 in ordinary memory. Inputs
must be readable and the output writable. Keep a fallback if any
precondition fails.

**Why it substitutes:** each of 16 iterations processes eight pairs of
128-bit vectors. It XORs corresponding lanes of the four inputs,
writes all 256 result bytes, then advances each pointer by 256. It
never reads the destination or writes an input. X0–X5, V0–V7 and
NZCV are caller-saved. The only instruction after the region is `ret`.
Use it for a full reconstruction, not a parity delta.

```sh
bin/accelerando certify raid5 --scope function --target neoverse-v3 --elf UNSTRIPPED_ELF --json
bin/accelerando bounds raid5 --scope function --target neoverse-v2
```

Keep the sized symbol `rebuild256`. For `--scope region`, also keep
`rebuild256_end`. Each receipt gives both core prices.

## What is optimal

Change any one input byte. The result changes, so a correct adaptive
reader must observe that byte. On one all-ones page with the rest
and the destination initially zero, all output bytes must also change. At most 16 bytes
fit in a transfer. On that **same execution** every correct program
therefore pays R ≥ 1,024 and W ≥ 256.

The [address proof](../../Accelerando/Results/Raid5/Least.lean) checks
that every execution of the witness reads each input sector once and
writes each output sector once. It minimizes worst-case traffic for
**any price nondecreasing in both counts**. The calibrated clocks also
charge scheduling, dependencies and contention. Their shared row
`ceil((3R + 5W)/(2c))` gives the lower bound at c = 5 on V3 and 4 on
V2. No other row raises the witness price.

The competitor relaxation gives away computation. It includes adaptive
reads and allows arbitrary auxiliary histories. Applying the result to
all AArch64 programs assumes the [ISA and accounting bridge](../../semantics.md#competitor-class):
the projected execution is faithful, observed input bytes fit in
charged reads, and changed output bytes fit in charged writes.
The witness decoder does not restrict competitors. The inline region's
smaller set of scratch registers is not part of the function rules.

## Why the warm case differs

After warmup the benchmark's destination already equals the answer.
If a correct program does not write an output byte, it must have observed
its old value: otherwise changing just that value would break correctness.
Thus [R ≥ 1,024 and R + W ≥ 1,280](../../Accelerando/Results/Raid5/Contact.lean)
still hold on every call. W ≥ 256 does not.

In the [free-computation relaxation](../../Accelerando/Results/Raid5/Readback.lean),
reading all five pages and writing only on mismatch attains 384 or 480
model cycles on a match. That strategy has a more expensive worst case.
Neither figure is a physical speed limit.

Several schedules tie at the model optimum. We chose this unroll from
the measured plateau. Against target-specific Clang, the advantage was
small on Graviton5 and changed sign between Graviton4 launches. Measure
the actual caller before replacing its code.
