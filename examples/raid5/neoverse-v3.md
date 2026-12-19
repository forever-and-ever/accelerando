# RAID-5 · Neoverse V3 hot-v1

[Theorem](../../Accelerando/Results/Raid5/NeoverseV3.lean) · [Receipt](../../evidence/neoverse-v3/raid5.json) · [Clock](../../Accelerando/Models/NeoverseV3/HotV1.lean) · [Measurement protocol](../../evidence/neoverse-v3/)

The [Graviton5 measurements](../../evidence/neoverse-v3/graviton5.tsv)
missed 1.2× on eight of eleven loops. For the calibrated targets see
[Neoverse V2 and V3](neoverse.md).

## Why 342 cycles

Each of the 16,384 input bytes can change the answer on its own.
A deterministic competitor that skipped one would produce the same
result after that byte changed. At 16 bytes per transfer and three
reads per model cycle, the lower bound is **⌈1,024 / 3⌉ = 342**.

The [120-byte region](../../kernels/raid5/aarch64/rebuild.S) runs 64
iterations. Each handles two consecutive 32-byte chunks with paired
loads, six vector XORs per chunk and paired stores. The region executes
1,857 instructions. Its 1,024 reads cost 342 cycles; the combined
1,280 transfers cost 320, and the dependency span is 204. No other
constraint raises the price.

Lean checks the [decoder](../../Accelerando/ISA/AArch64/Decode.lean),
[safe execution](../../Accelerando/Results/Raid5/Arm.lean), exact price
and bound against arbitrary adaptive readers with free computation.
The correspondence of this slice to hardware and the
[replay and read-accounting bridge](../../semantics.md#competitor-class)
for arbitrary AArch64 programs are assumptions. The result does not
assert a silicon minimum.

## Replacement contract

```c
#include "rebuild.h"
rebuild(out, a, b, c, d);
```

Compile [rebuild.S](../../kernels/raid5/aarch64/rebuild.S) with the
[shared header](../../kernels/raid5/rebuild.h) for little-endian AAPCS64
with Advanced SIMD enabled. Pass five disjoint 4,096-byte regions aligned
to 4,096. Inputs are readable, output writable, all ordinary memory.
Keep a fallback for other sizes, aliasing, alignment or CPU features.

**Substitution argument:** the loop reads only the four surviving pages,
overwrites every output byte with their corresponding XOR and leaves
inputs unchanged. X0–X5, V0–V7 and NZCV are caller-saved. The only
instruction after the certified region is `ret`. This is reconstruction,
not an update of old parity. Check the caller's layout and cache regime
before inferring a speedup.

```sh
bin/accelerando certify raid5 --target neoverse-v3 --model hot-v1 --json
bin/accelerando certify raid5 --target neoverse-v3 --model hot-v1 --elf path/to/unstripped-binary
```

Both check the exact bytes between `rebuild` and `rebuild_end` and the
return instruction. The first cross-assembles the kernel with Clang.
