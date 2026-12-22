# Crucible · Graviton5

[Protocol and costs](../../semantics.md#crucible-protocol) frozen at
`5b41ac8` before three c9g.medium launches. 12 conversions × eight
unrolls × paired or separate stores. Each cell pools six windows of
131,072 calls. All arms keep the same five-instruction call loop.
Timing is gross, with no overhead subtraction.

| Host | Worst clock factor | Ratio misses /96: 10:9 | Parity | Instruction count | Minimum speedup¹ |
|---|---:|---:|---:|---:|---:|
| a | 1.1945 | 22 | 91 | 96 | 1.1630× |
| b | 1.1923 | 19 | 94 | 96 | 1.1566× |
| c | 1.1988 | 24 | 89 | 96 | 1.1496× |

¹ At 8192 output bytes the instruction tie-break chooses g=8.
Minimum across the twelve types and both metrics against the
fastest corresponding compiler control. This is an aligned,
hot, reusable buffer. No general-purpose writer, allocation,
transcoding other than Latin-1 expansion or dispatch in these rows.
None of the eight pacing variants won on both metrics.

[What would it take to win by 10%?](../../semantics.md#effect-margin)
Lean replays all 36 selected cycle totals against a separate **conditional**
limit of 2.08 logical 16-byte patches per user cycle plus 256 per window.
Any winning measurement would contradict at least one premise of that
limit. Rival code need not share a refill, loop form or scheduling rule.

All 576 forecasts met the factor-1.20 gate. **The stricter paired
contrast failed**: 65/288 split-to-paired ratios outside a factor
of 1.04 from 10/9. Every split was slower; the typical ratio was
closer to 1.08. The slowest selected mean across hosts was 267.79
cycles, below the nominal 288. The nominal rate is not a lower bound
on the hardware. Counts reconciled within 0.001 instructions per call.

| Host | Releases | R at 340 µs | Null p99 | Peak (µs) | Engagements in forecast | Slow STR/STP | Scalar slow/fast |
|---|---:|---:|---:|---:|---:|---:|---:|
| a | 501 | .999 | .131 | 340.002 | 6/529 | 1.1434 | 1.0000 |
| b | 398 | .994 | .121 | 340.002 | 13/479 | 1.1342 | 1.0000 |
| c | 408 | .999 | .132 | 340.002 | 0/434 | 1.1462 | 1.0000 |

R is the length of the mean unit vector of release phases. The null
draws the same number of timestamps without replacement within each
quarter (100 trials). Engagements clustered near half a period rather
than the forecast quarter or five eighths. This is evidence of
selective periodic variation, not a cause or a measure of energy.

```sh
bin/accelerando certify crucible --json
bin/accelerando validate crucible --table   # exits nonzero on the ratio gate
bin/accelerando probe crucible --target neoverse-v3 --cohort hammer /tmp/hammer
# On one pinned Graviton5 CPU with user-space perf counters:
/tmp/hammer > /tmp/run.tsv
bin/accelerando validate crucible --cohort hammer --samples /tmp/run.tsv
```

The compressed TSVs contain both sections of each launch, separated
by the scalar gap duration. [Build](../../tools/forge.py) the frozen
worker with Clang 23.1.7 and LLD. Replay of the committed traces
needs no VM.

## Attacking the bandwidth premise

[Battery](../../semantics.md#store-bandwidth-stress) frozen at
`28426e8`. These six-window means are fresh measurements, not
part of the 576 cases above. Fill stores alternate two nonzero
values on every byte; the 32→64 trials are actual conversions.

| Host | Peak of 94 fills (B/cycle) | Best 32→64 relative to g=8¹ | Zero + byte stores / g=8 time |
|---|---:|---:|---:|
| a | 31.9988 | 1.0362× | 6.189× |
| b | 31.9986 | 1.0297× | 6.208× |
| c | 31.9986 | 1.0085× | 6.189× |

¹ Fastest of 32 alternatives, mixing SVE and integer loads/stores
in different proportions. Some were faster. None violated the
2.08-patch bound. These are executable controls, not certified optima.

All three Linux guests advertised SVE and SVE2, not SME, MOPS
or LS64. DC ZVA cleared 64 bytes. The [V3 guide](https://developer.arm.com/documentation/110079/0002)
lists two store-address pipelines and peak store rates in §§3.9,
3.15. It does not prove the aggregate bound across arbitrary mixtures.

Diluting the Latin-1 pair with a scalar chain moved the modal
engagement from +70 to +170 µs. Doubling the scalar block did not
consistently delay it further. With six chains, entry edges vanished
but 83–89% of split blocks were *slow*. A lack of edges does not
imply full speed.

```sh
bin/accelerando probe crucible --cohort battery --target neoverse-v3 /tmp/battery
bin/accelerando validate crucible --cohort battery --table
```
