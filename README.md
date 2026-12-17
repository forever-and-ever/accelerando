# RAID-5 reconstruction on Zen 2

[The 73-byte loop](rebuild.S) reconstructs one missing 4 KiB page from
four survivors. Its [Flint](Flint.lean) price is **256 core cycles**.
[Rebuild.optimal](Seal.lean) proves correctness and excludes every cheaper
replacement under the [contract](semantics.md).

[Next proof: ASCII validation and the electricity screen](impact/README.md)

## Why 256

Flip the low bit of any one of the 16,384 input bytes. The corresponding
output byte must change. If a program skipped that byte, it would observe
the same answers, take the same branches and return the same output.
Consequently *every* correct execution must observe *every* input byte.
At two 32-byte reads per cycle the minimum is 256 cycles.

[The lower bound](Bound.lean) gives the challenger arbitrary private state
and computation. A read can even gather 32 unrelated bytes. The proof
counts observations rather than enumerating instructions.

The loop processes two vectors per iteration. Its 512 reads use both
general address pipes. Keeping the output pointer separate lets all 128
stores use base-plus-displacement addressing. An indexed store competes
with reads in Flint: (512 + 128) / 2 = 320 cycles. A separate pointer
increment costs less than that contention.

[Decode.lean](Decode.lean) decodes the witness and assigns the clock events.
[Machine.lean](Machine.lean) proves that each iteration safely extends the
correct output prefix by 64 bytes. It checks the branch target, termination
and the price of the resulting dynamic trace. The page uses 897 dynamic
instructions. Its modeled span is 157 cycles, below the resource limit.

The ISA assumptions are the semantics of the decoded forms and the mapping
of ordinary x86 memory access to the observation interface. The decoder
covers only the witness. The exclusion proof does not assume competitors
use those forms. There is no formal refinement from a complete x86 ISA
specification. Optimality concerns Flint, not silicon.

## Validation

Ryzen 9 3900XT, Linux x86-64. User-mode core cycles per page, hot L1,
one worker in the Slurm timing partition. Medians of 27 batches of
10,000 calls per implementation, with rotating order and 500 warmup calls
per batch. Measurements include the call, `vzeroupper` and return. The
model ends before cleanup. [Raw counts](evidence/zen2.tsv).

| Implementation | Flint | Observed | Error factor |
|---|---:|---:|---:|
| Certified loop | 256 | 260.09 | 1.0160 |
| Indexed stores | 320 | 323.08 | 1.0096 |
| Three vectors + tail | 256 | 260.09 | 1.0160 |
| Five 128-bit vectors + tail | 512 | 516.09 | 1.0080 |
| Explicit loads and XOR tree | 256 | 276.09 | 1.0785 |
| 128-bit tree, indexed stores | 640 | 643.15 | 1.0049 |
| Rolling prefix | 520 | 512.21 | 1.0152 |
| Scalar 64-bit | 1,024 | 1,080.28 | 1.0550 |
| Scalar 32-bit, indexed stores | 2,560 | 2,544.78 | 1.0060 |

The first two rows use addressing modes studied during calibration. The
last seven are [held-out implementations](controls.S). The largest median
error factor was **1.0785**. The tree and the certified loop tie in the
model but not on hardware. The rolling prefix carries a dependency across
vectors; span alone sets its price. These observations concern the page
kernel, not disk throughput or unrelated x86 workloads.

## Replay

On the measurement host, with Lean 4.33.1 (Std only), uv, GCC, GNU
binutils and AVX2:

```sh
./check
./check --measure /tmp/rebuild-new.tsv
```

The first command checks the Lean proof, matches the image to the linked
ELF, recomputes the recorded error factors and compares each implementation
with bytewise XOR. The second also measures that executable. It requires
Slurm and access to the user-mode CPU cycles counter. The output file
must not exist.

The assembly uses the System V AMD64 argument order
`rebuild(output, a, b, c, d)`. All five pointers must satisfy the
[entry conditions](semantics.md#boundary).
