# Store history on Graviton5

[Freeze](https://github.com/forever-and-ever/accelerando/commit/1e53716319c8614f5c023a925887a9f0ec42a8c7) · [protocol](../../semantics.md#a-store-history-experiment) · [worker](../../tools/arbitration.py) · [recency law](../../Accelerando/Models/Recency.lean)

The cost of a hot 32-byte XOR depends on **where previous groups
wrote**. In the scalar pilot, changing from 12 to 13 distinct destination
lines raised cost from 2.07 to 2.39 cycles. Keep the six 16-byte bank
numbers distinct, but move both sources to the opposite half of each
128 bytes, and the jump disappears.

The predictor promotes the referenced destination line to the front of
a 12-line stack even on a hit. Charge a fraction of the pilot jump
equal to the fraction of misses, provided at least one source shares
address bit 6 with the destination.

| Fresh launch | Worst factor, 432 scalar cases | Mean absolute error (cycles) | Next best, 13 lines | FIFO, 12 lines |
|---|---:|---:|---:|---:|
| a | 1.02957× | .01021 | .01897 | .02380 |
| b | 1.02945× | .01015 | .01891 | .02383 |

This narrowly passed the 1.03× test. Outside those placements, fitting
the same rule with separate endpoints missed by up to 1.056× on
colliding banks and 1.179× on paired vector stores. The evidence
discriminates predictors for one workload, not physical buffer designs.

## Replay

```sh
bin/accelerando history --table
bin/accelerando probe xor256 --target neoverse-v3 --cohort knots /tmp/knots
# Run on a single-vCPU Graviton5 Linux guest with user PMU access:
/tmp/knots > knots.tsv
# Back in this tree:
bin/accelerando history --samples knots.tsv
```

Each letter in `cohort.json` is a destination offset: a = 0, b = 128,
and so on in bytes. Each word fixes one loop body. Source offsets
advance by 128 bytes per group. The suffix of a knots label gives
(A,B,D) offsets in units of 16 bytes. The 18 words were selected
for disagreement among models, before these launches.

Pilots: `arbitrage` varies unroll and entry padding and supplies the
12/24 calibration medians. `arbl` drops everything except loads and
loop control. `grouping` crosses 12, 13 and 21 groups with the 64
aligned triples. `rows` varies line sharing and adjacency.
`reuse` varies store order at fixed unroll 27. The last three
exploratory probes check retired counts but lack the output oracle
used in both held-out launches.
