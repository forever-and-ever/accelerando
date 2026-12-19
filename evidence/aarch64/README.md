# Graviton measurements

[Result and ABI](../../examples/raid5/neoverse.md) · [Contract](../../semantics.md#aarch64-transfer-experiment) · [Launch manifest](runs.json) · [Sources](../../calibration/raid5/aarch64/)

## Frozen tests

Score a variant by the larger of measured/predicted and its reciprocal.
A launch passes only if **every** median is within 1.2×. Each row below
gives the worst factor and misses across both launches on that chip.
Two previously measured witnesses are scored separately as anchors.
All anchor checks passed.

| Prices frozen before collection | Neoverse V3 · Graviton5 | Neoverse V2 · Graviton4 |
|---|---|---|
| [Blind](blind.tsv) · [`cc7bb05`](https://github.com/forever-and-ever/accelerando/commit/cc7bb051e0422237488d9d147d904e0e8b009be2) | v2 · 1.4576× · 6/28 | v1 · 1.2826× · 6/28 |
| [Reserve](reserve.tsv) · [`ae191ac`](https://github.com/forever-and-ever/accelerando/commit/ae191ac472faa588a89c7d202f41a582b5784745) | v3 · 1.3220× · 2/38 | v2 · 1.2372× · 2/38 |
| [Trial](trial.tsv) · [`1e649db`](https://github.com/forever-and-ever/accelerando/commit/1e649db3cf51ddf95ce26fd50408265cc52f30d9) | v4 · 1.1779× · 0/36 | v3 · 1.1764× · 0/36 |

The [V3 pilot](../neoverse-v3/) missed on 8/11. The next clocks used
`fit` and `order`. `blind` exposed `columns`, `stripe3` and `stripe5`;
`skew` reuses `pair128`'s bytes at a different fetch phase. We added
`address` and `phase` to separate stride, lane order and dependency
effects. `reserve` exposed `crossfeed` on V3 and `octaves` on V2.
`pulse` varied width, unroll and whether a carried value reaches a store.
Each failed cohort became training data for its successor.

`trial` has 14 hand schedules and four distinct GCC outputs. Worst GCC
factors were 1.0799× on V3 and 1.1059× on V2. Both chips contributed to
calibration. These tests held out implementations, not CPUs or algorithms.
The denominators count case/launch pairs, not independent programs.

## Same-launch comparisons

User cycles per complete call, medians in launch order. Compare **within
a row**, not across binaries. The matched Clang and GCC builds target
`-mcpu=neoverse-v3` or `-mcpu=neoverse-v2` as appropriate.

| Chip | Cohort | `rebuild256` | Generic Clang | Matched Clang | Matched GCC | Matched GCC unrolled |
|---|---|---:|---:|---:|---:|---:|
| G5 | reserve | 421.07 / 423.01 | 541.20 / 524.85 | 437.97 / 428.97 | — | — |
| G4 | reserve | 532.46 / 535.45 | 694.99 / 686.12 | 534.43 / 531.53 | — | — |
| G5 | trial | 422.92 / 420.75 | — | — | 549.18 / 547.23 | 476.73 / 474.11 |
| G4 | trial | 530.96 / 534.76 | — | — | 667.86 / 613.57 | 584.65 / 580.04 |

The kernel's interquartile range was 0.8–2.4% of the median in these
launches. Some controls varied much more: up to 11.1% in `trial`. Small
ranking differences do not establish a reliable advantage.

## What constrains the clock

[AWS's processor table](https://github.com/aws/aws-graviton-getting-started/blob/dbb9d70887444b2a13f661b0e862a5088fe6164f/README.md)
maps G4 to Neoverse V2 (Armv9.0-A) and G5 to Neoverse V3 (Armv9.2-A).
Both have 128-bit NEON and SVE2. Arm's Software Optimization Guides for
[V2 r0p2, issue 3.0](https://documentation-service.arm.com/static/668bc0a369e89f01e39c4668)
and [V3 r0p2, issue 4.0](https://developer.arm.com/documentation/110079/0002)
give pipeline assignments (table 2-1), instruction forms (section 3) and
dispatch limits (section 4.1).

| Arm quantity | V2 | V3 |
|---|---:|---:|
| Shared load/store-address paths | 2 | 1 |
| Load-only / store-address-only paths | 1 / 0 | 2 / 1 |
| Peak dispatch, macro-ops / micro-ops per cycle | 8 / 16 | 10 / 20 |
| Q-pair LDP, latency / peak instructions per cycle | 6 / 1.5 | 6 / 1.5 |
| Q-pair STP, latency / peak instructions per cycle | 2 / 1 | 2 / 1 |
| Advanced SIMD EOR, latency / peak instructions per cycle | 2 / 4 | 2 / 4 |

The witness has 512 paired loads, 128 paired stores and 768 XORs.
Pricing these families in isolation gives 342, 128 and 192 cycles
respectively on **both** cores. Their maximum misses the measured
difference. Instruction peaks do not specify joint service. The clocks
borrow latencies and V3-style grouping, but fit the shared weights,
core scale, issue rates, overlap and address/arrival rules. A packet
is not a vendor macro-op. The V2 model reuses the grouping abstraction,
not V2's literal dispatch limits.

Two schedules, `spread8` and `burst`, have identical decoded operation
streams if memory offsets are erased. V3 took 1,601 vs 2,909 cycles;
V2 took 1,597 vs 2,880. The ratio exceeds 1.2² on each chip.
Lean checks the identical keys and disjoint accuracy intervals. No
choice of weights on that projection can fix the discrepancy.

[Remove one term](ablation.tsv) from the final clock without refitting.
`changed` counts altered predictions, `closer` those improved by removal,
`above_1.2` the resulting misses. `fit` includes all 350 earlier grouped
comparisons. `holdout` includes the 72 trial comparisons and eight anchors.
Removing shared service creates 15 holdout misses; removing the width
discount creates six. Removing store skew fixes no misses but improves
all eight holdout predictions it changes, despite creating nine training
misses. Separate vector-execution and branch rows never change a price.

`issue` removes the whole issue row; `width`, `skew` and `address`
remove only F, B and A respectively. `reuse` keeps base store service.
`overlap` removes the joint term but retains depth and service. `span`
and `groups` omit just the respective final maximum, not packet timing
inside other terms. These comparisons test dependence on a term, not
whether its proposed physical mechanism is true.

## Replay

```sh
./check
bin/accelerando validate raid5 --target neoverse-v3 --table
bin/accelerando validate raid5 --target neoverse-v2 --table
bin/accelerando distinguish raid5 --target neoverse-v3
```

Use `--model hot-vN` to score an earlier revision through its holdout.
`validate` returns nonzero for any miss or unscorable launch. `check`
expects the recorded failures. The base TSV for each cohort binds
its original predictions, clock digest and linked function bytes
including `ret`. Suffixes `.locality` and `.rendezvous` denote later
replays. The receipt's region stops before `ret`.

[Clang 23.1.7](../../calibration/raid5/aarch64/compiler.S) and
[GCC 16.2.0](../../calibration/raid5/aarch64/gcc.S) snapshots come from
[the same C loop](../../calibration/raid5/aarch64/compiler.c). Flags
appear above each schedule. GCC `-O2` and `-O3` coincided, as did the
two Neoverse schedules at each unroll setting. For GCC use `-S` then
assemble with Clang targeting `aarch64-linux-gnu`. Compare the SHA-256
of the complete `compiled` function to the corresponding forecast row.
The snapshots let other compiler versions replay the original bytes.

## Collect another launch

```sh
bin/accelerando probe raid5 --target neoverse-v3 --cohort trial ./worker
# On one matching AArch64 Linux vCPU, after checking the printed SHA-256:
./worker measure > run.tsv
# On the build host:
bin/accelerando validate raid5 --target neoverse-v3 --samples run.tsv --table
```

Use a single-CPU affinity mask. Verify the instance and CPU identity
separately: a standalone TSV identifies the cohort, not the chip.
`reserve` requires SVE2, including for its initial correctness check. The other cohorts use Advanced SIMD.
The guest needs user cycles and instructions in an unmultiplexed perf
group. No nominal frequency conversion or subtraction of wrapper cost.

The [worker](../../calibration/raid5/aarch64/probe.c) checks 64 stripes
and input preservation before timing. Each of 27 rounds rotates the
order, warms 500 calls per variant and records 10,000 calls on the
same contiguous pages. The destination already contains the answer
after warmup. Counters include the five argument moves, call, return
and loop control. Elapsed nanoseconds are separate. The scorer checks
retired instruction totals within 1% of the decoded path plus nine per
call. `--table` reports medians and interquartile ranges per launch.

[Manifest](runs.json): 23 intact launches, one pilot and 22 grouped,
on single-vCPU Nitro guests (`c9g.medium` and `c8g.medium`). No claim
of exclusive physical host ownership. Three more guests returned
incomplete console data: two G4 `pulse` and the second G5 `trial`
attempt. Their replacements ran the same ELF; `g4-pulse-c` and
`g5-trial-r` are the intact retries. No complete run was discarded.
The manifest records whole-worker digests at collection and hashes of
uncompressed samples. A local rebuild can change the caller; replay
checks source identity and per-function digests, not whole-ELF equality.
