# RAID-5 · Zen 2

[Theorems](../../Accelerando/Results/Raid5/Zen2.lean) · [Receipt](../../evidence/raid5.json) · [Measurements](../../evidence/README.md)

## Function: 257 cycles

[Function proof](../../Accelerando/Results/Raid5/ZenCall.lean) · [Receipt](../../evidence/function.json)

Two independent callers can supply the same data and registers but
different return addresses at entry RSP. Returning to the right one
requires information from that slot, even if the rival avoids `ret`.
That observation and 16,384 essential input bytes require at least
513 read transfers. Two per cycle give **257**, rounded per invocation.
The 77-byte symbol meets it including `vzeroupper; ret`.

## Inline region: 256 cycles

Flip one bit of any surviving byte. The answer must change. If an
execution never observed that byte, it could replay identically after
the flip. So every correct execution needs all 16,384 input bytes.
At most 32 bytes per charged transfer and two transfers per model
cycle give **16,384 / 32 / 2 = 256**.

The 73-byte region does 512 reads and 128 stores. Advancing the output
pointer separately keeps indexed stores off the read path. Lean checks
decoding, safe accesses, the loop invariant, termination, the output
bytes and the exact price. Competitors can use arbitrary adaptive probes
and free computation. The checked decoder restricts only the witness.

**Scope.** The correspondence of the instruction slice to x86-64 and
the replay and read-accounting argument for arbitrary x86 programs remain
[assumptions](../../semantics.md#competitor-class). The proof is about the
model. The latest clock missed the 1.2× prediction target on **3 of 8**
fresh schedules, worst **1.306×**. No silicon optimum follows.

## Replay

```sh
lake build                                  # proofs, Lean 4 + Std
bin/accelerando certify raid5 --scope region --json
bin/accelerando certify raid5 --scope function --json
./check                                     # replay proofs, evidence and counterexamples
bin/accelerando validate raid5 --table       # exits 1 on the recorded accuracy failures
```

## Replacement contract

```c
#include "rebuild.h"
rebuild(out, a, b, c, d);
```

Compile [rebuild.S](../../kernels/raid5/rebuild.S) and include
[rebuild.h](../../kernels/raid5/rebuild.h). Use System V AMD64 with AVX2 and
OS support for YMM state. Pass five disjoint, page-aligned 4,096-byte
regions of ordinary memory. Read all four inputs; write the whole output.
Keep the original path for other sizes, aliasing, alignment or CPUs.

**Substitution argument:** the call overwrites each output byte with the
XOR of the corresponding four inputs, independent of the old output.
Inputs are unchanged. The function uses only caller-saved registers,
clears upper lanes and returns through the caller’s slot. This replaces exactly that operation,
not an in-place update or a variable-width RAID API.

```sh
bin/accelerando certify raid5 --scope function --elf path/to/unstripped-binary
```

This checks the complete `rebuild` symbol in the named ELF. The region
receipt separately binds `[rebuild, rebuild_end)`. Dispatch, caller safety and application speedup are separate checks.
Benchmark the real page layout and working set before switching.
