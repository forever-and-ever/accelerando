# Accelerando

Lean proofs of what a computation must cost, paired with machine code
that attains the bound under a specified processor model.

| Result | Target | Lower bound | Witness | Measured |
|---|---|---:|---:|---:|
| [RAID-5: recover 4 KiB from four pages](kernels/raid5/rebuild.S) | x86-64 AVX2 · Zen 2 · hot-v1 through v4 | 256 cycles | 256 cycles | 260.10 cycles incl. wrapper |

[Theorems](Accelerando/Results/Raid5/Zen2.lean) · [Contract](semantics.md) · [Receipt](evidence/raid5.json) · [Measurements](evidence/README.md) · [Library guide](docs/library.md)

## Why 256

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
[assumptions](semantics.md#competitor-class). The proof is about the
model. The latest clock missed the 1.2× prediction target on **3 of 8**
fresh schedules, worst **1.306×**. No silicon optimum follows.

## Replay

```sh
lake build                                  # proofs, Lean 4 + Std
bin/accelerando certify raid5 --json         # compare an ELF region to the proof
./check                                     # replay proofs, evidence and counterexamples
bin/accelerando validate raid5 --table       # exits 1 on the recorded accuracy failures
```

Use [Elan](https://github.com/leanprover/elan) for the pinned Lean version.
The CLI also needs uv, GCC and GNU binutils on Linux x86-64. Full replay
executes the kernels and needs AVX2. Only fresh measurements need Slurm
and a CPU cycles counter.

## Replacement contract

```c
#include "rebuild.h"
rebuild(out, a, b, c, d);
```

Compile [rebuild.S](kernels/raid5/rebuild.S) and include
[rebuild.h](kernels/raid5/rebuild.h). Use System V AMD64 with AVX2 and
OS support for YMM state. Pass five disjoint, page-aligned 4,096-byte
regions of ordinary memory. Read all four inputs; write the whole output.
Keep the original path for other sizes, aliasing, alignment or CPUs.

**Substitution argument:** the call overwrites each output byte with the
XOR of the corresponding four inputs, independent of the old output.
Inputs are unchanged. The region uses only caller-saved registers;
`vzeroupper` and `ret` follow it. This replaces exactly that operation,
not an in-place update or a variable-width RAID API.

```sh
bin/accelerando certify raid5 --elf path/to/unstripped-binary
```

This checks `[rebuild, rebuild_end)` and the wrapper bytes in the named
ELF. Dispatch, caller safety and application speedup are separate checks.
Benchmark the real page layout and working set before switching.

## Develop

- [Portable pipelines, lower bounds and certificates](docs/library.md)
- Agent skills: [adopt](skills/accelerando/SKILL.md) · [model a target](skills/accelerando-target/SKILL.md) · [prove a result](skills/accelerando-prove/SKILL.md)
- [Rust workload measurements](impact/README.md)

[MIT-0](LICENSE)
