# JSON serializer trials

Two EC2 `m8a.medium` allocations ([A](a/), [B](b/)), each with one
AMD EPYC 9R45 vCPU. Linux 6.12.120, Rust 1.100.1, Cargo release.
Both ran the [same executables](builds.json). No timing comes from emulation.

Each number is throughput of the [patch](../../examples/json/) relative
to one control. Higher than 1 favors the patch. Ranges span **six
launches per build**, three per VM. Each launch gives the median of 24
paired elapsed-time ratios. Generic uses no target flags; v3 uses
`-Ctarget-cpu=x86-64-v3`.

| Input | Generic / stock | Generic / PR | Generic / sink | v3 / stock | v3 / PR | v3 / sink |
|---|---:|---:|---:|---:|---:|---:|
| Twitter | 1.508–1.518 | 1.089–1.115 | 1.484–1.510 | 1.483–1.503 | 1.055–1.080 | 1.505–2.398 |
| Tweet texts | 5.620–5.940 | 1.581–1.593 | 5.778–6.059 | 5.525–5.793 | 1.190–1.219 | 5.747–6.105 |
| CITM | 1.119–1.137 | 1.102–1.143 | 1.111–1.125 | 1.093–1.105 | 1.067–1.102 | 1.099–2.210 |
| Canada | 0.971–1.015 | 0.980–0.993 | 1.000–1.002 | 0.987–1.007 | 0.978–0.998 | 0.998–1.002 |
| 16 B | 1.043–1.349 | 1.246–1.277 | 1.171–1.224 | 0.998–1.257 | 1.251–1.286 | 1.115–1.800 |
| 128 B | 1.550–1.608 | 1.041–1.074 | 1.558–1.605 | 1.542–1.642 | 1.018–1.058 | 1.512–1.612 |
| 4096 B | 4.846–5.655 | 1.574–1.930 | 4.835–5.634 | 5.800–5.948 | 1.280–1.356 | 5.782–5.966 |
| Dense | 1.279–1.358 | 2.570–2.625 | 1.348–1.438 | 1.279–1.353 | 2.483–2.568 | 1.264–1.420 |
| Sparse | 2.319–2.428 | 1.328–1.375 | 2.313–2.370 | 2.323–2.469 | 1.329–1.340 | 2.361–2.419 |

On Twitter, even against the identical private sink, the patch gained
at least 48% throughput. This comparison isolates the scanner **and
its writer integration**, not the assembly alone. The high end of the
v3 sink range comes from [one launch](a/v3-3.tsv) where the sink-only
control took 1.67M cycles instead of about 1.05M. The patch stayed near
0.70M. The largest loss was 2.94% more time on Canada.

## What ran

The [race](../../examples/json/race.rs) times `serde_json::to_vec` on
the same parsed `Value`, including allocation, dispatch, writes and
dropping the result. Parsing and warmup are outside the timer. Each
round uses a different permutation of the four arms:

0. Unmodified serde_json 1.0.157.
1. Same release with [PR #1366’s serializer](https://github.com/serde-rs/json/blob/3aaac19d42b4cc4ad6cf796bcad00a7139cfcf5c/src/ser.rs).
2. Stock scanner with the [private sink](../../examples/json/sink.rs).
3. Same sink, certified scanner and [writer](../../examples/json/writer.rs).

The TSVs record output bytes per call, zero-based round and arm, calls
per batch, total user cycles and elapsed ns. Multiplexed counters abort
the run. Each launch must beat **all three controls** by at least 1.03×
on Twitter and 1.10× on either tweet texts or 4096 B. No case may take
over 5% longer than any control.

Twitter, CITM and Canada are complete [json-benchmark documents](https://github.com/serde-rs/json-benchmark/tree/17b13dd2d7a5e5fdd5594e847077932f955b5e2b/data).
Tweet texts are an array extracted from Twitter. Fixed lengths are
clean ASCII. Dense and sparse have three escapes in four bytes and
one in 64, respectively. These inputs guided tuning; the replications
check run variation, not other workloads.

## Limits

Earlier standalone calls lost on short strings. A scanner-only patch
with the same two certified regions beat the PR on Twitter, but one
v3 launch ran at 0.867× stock throughput on 16 bytes. Its three-arm
measurements are not part of the four-arm comparison.

Do not infer a win on machines without AVX-512. A [fallback diagnostic](fallback/)
on a Ryzen 9 3900XT lost to stock on several cases, including 0.879×
on dense escapes in the generic build. These two Slurm runs used the
same sources except that the race asserted AVX-512BW was **absent**
instead of requiring native support. They are outside the EPYC gate.

## Replay

From the repository root:

```sh
sha256sum -c evidence/json/SHA256SUMS
python3 tools/serializer.py
bin/accelerando certify json-prefix --json
```

To rebuild, use Python 3.12+, the pinned Rust release, GCC, GNU
binutils, GitHub CLI and the crates.io archive for serde_json 1.0.157.
The harness checks the symbol and every live inline copy in the final
ELFs against the guard executable. Each measured race has one inline
copy and each formatter verifier has three.

```sh
python3 examples/json/trial.py --pack /tmp/json-bundle
bin/accelerando certify json-prefix --elf /tmp/json-bundle/primary-generic-race --json
```

On a dedicated one-vCPU Linux guest with AVX2, BMI2, AVX-512BW/VL and
user cycle counters, run `./measure /tmp/samples` from the bundle.
Back in the repository, `python3 tools/serializer.py /tmp/samples`
scores a new allocation. For a local Slurm timing worker use
`--measure /tmp/samples` instead of `--pack`.
