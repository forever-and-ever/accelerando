# Widen · Graviton5

Twelve fresh single-vCPU c9g.medium launches. 389,934 observations
covering both signs and all twelve type pairs. The 8 KiB output test compares throughput against the fastest
external control at **each** offset, separately for cycles and wall time.
Ranges are the six per-launch medians. A win requires both metrics. A pass
requires ≥5% median gain on both in that launch.

| Conversion | By cycles | By elapsed time | Wins | Pass |
|---|---:|---:|---:|---:|
| u8 → 16 | 1.138–1.223× | 1.139–1.222× | 95/96 | 6/6 |
| i8 → 16 | 1.141–1.192× | 1.141–1.203× | 95/96 | 6/6 |
| u8 → 32 | 1.154–1.197× | 1.156–1.211× | 96/96 | 6/6 |
| i8 → 32 | 1.147–1.204× | 1.138–1.204× | 96/96 | 6/6 |
| u16 → 32 | 1.157–1.206× | 1.158–1.205× | 92/96 | 6/6 |
| i16 → 32 | 1.121–1.167× | 1.129–1.170× | 94/96 | 6/6 |
| u8 → 64 | 1.309–1.390× | 1.308–1.390× | 96/96 | 6/6 |
| i8 → 64 | 1.298–1.376× | 1.285–1.371× | 96/96 | 6/6 |
| u16 → 64 | 1.302–1.389× | 1.302–1.388× | 93/96 | 6/6 |
| i16 → 64 | 1.347–1.396× | 1.346–1.395× | 94/96 | 6/6 |
| u32 → 64 | 1.145–1.187× | 1.144–1.186× | 93/96 | 6/6 |
| i32 → 64 | 1.131–1.206× | 1.125–1.206× | 95/96 | 6/6 |
| buffer | 1.099–1.117× | 1.101–1.117× | 358/384 | 6/6 |
| vector | 0.891–1.049× | 0.891–1.051× | 208/384 | 0/6 |

**Twist** (first twelve rows): Public `widen` vs Rust zip/From and a
restrict loop in Clang 23 targeting Neoverse V3. Sixteen offset pairs;
every natural residue modulo 16 for both pointers, not a Cartesian
product. Fixed calls alternate two hot inputs to change every output
sector. Rust 1.100.1, generic (0) and Neoverse V3 (1), static musl,
fat LTO. Each cell is a median of 27 shuffled rounds including the
indirect call. No correction for loop or timer overhead.

**Folio** (last two rows): Latin-1 to UTF-16. The reusable buffer adds
`encoding_rs` 0.8.44 (default features), explicit NEON and scalable SVE
controls. Against `encoding_rs` alone, the wall-time ratio was
1.525–1.565×. For a new vector, compare `append` against collecting a
mapping and zero-initializing then converting with `encoding_rs`.
Include allocation, observation and destruction. Keep the standard
collector if you can't reuse storage.

| Other Latin-1 workloads | Buffer, elapsed | New vector, elapsed |
|---|---:|---:|
| 128 sorted lengths around 4096 | 1.111–1.185× | 0.980–1.045× |
| Same lengths shuffled | 0.961–1.182× | 0.971–1.039× |
| Shuffled short records | 1.043–1.115× | 0.922–0.962× |
| 1024 rotating inputs | 0.916–0.988× | 0.930–0.999× |

## Can a better scheduler repair the model?

Lean proves that independently splitting any of the seven static STPs
into two STRs, with branch relocation, preserves the entire cast-v1
trace. There are 128 distinct binaries per conversion. We linked both
extremes. The split body has strictly more instructions.

In Twist, 178/1,584 paired and 1,030/1,584 split medians exceeded
1.2× error on the frozen 4096–16384 byte output set. Of the 1,584
pairs, 1,185 differed by over 5%. The split body won by over 10% in
11 cases and lost by over 10% in 810. So the shorter binary is a
useful tie-breaker here, not a physical dominance theorem.

At `twist0-a/u32_64_1024_60_56_fi` the two median counts were
132,469 and 179,842 cycles per 512 calls. Their ratio exceeds 1.15².
[Widen.blind](../../Accelerando/Results/Widen/Receipt.lean) excludes
**every** rational point prediction from the shared trace at 1.15×
for those two readings. This statement is about the recorded medians.
An optimizer must retain the paired instruction boundary to even try
to predict the difference at fixed inputs and placement.

## Replay

- [Freeze](freeze.json) · [driver](../../calibration/widen/meter.c) · [controls](../../calibration/widen/control.c) · [Rust](../../calibration/widen/worker.rs)
- `bin/accelerando certify widen` checks the 24 linked bodies.
- `bin/accelerando validate widen --table` replays all launches. The
  nonzero exit records the failed accuracy and allocation gates.
- `bin/accelerando probe widen --target neoverse-v3 --cohort twist-generic PATH`
  rebuilds a static ELF. Use `twist` or `folio`, followed by
  `-generic` or `-neoverse-v3`. The [builder](../../tools/widenbench.py)
  requires the pinned crate archives in Cargo's cache and the
  `aarch64-unknown-linux-musl` Rust target. Run on one SVE-enabled Linux
  vCPU with user PMU access. Pass its stdout back with `--cohort` and
  `--samples` to `validate`.
