# Load limits and dependent calls

[Protocol](../../semantics.md#cascade-clock-discrimination) ·
[Probe](../../calibration/fold/) ·
[Freeze](https://github.com/forever-and-ever/accelerando/commit/6d02661e2379527c286a6b6a241f2faf6f3591c8)

Three Graviton5 c9g.medium launches. Each ran the same 96 linked entry
points (75 distinct byte strings) at all eight displacements. Each
model forecast every symbol, not just its own winners. The forecasts
differed on 864 of 2,304 cases. Error is the factor in either direction.

| GPR results/tick | Mean absolute cycles missed | Over 1.20× | Worst |
|---|---:|---:|---:|
| 4 (ports) | 2.005 | 1,587 | 1.572× |
| 5 (pairs) | 2.171 | 1,684 | 1.688× |
| 6 (open) | 2.380 | 1,882 | 1.688× |

Even the closest policy missed 851 of 870 placements with a pair
crossing a 64-byte line and 736 of 1,434 without one. All profiles
give six ticks for four aligned words. The two-pair tree took 7.50
cycles. A single load and a single pair reduced by one gate took
4.00 and 5.00 cycles, as predicted, on line-contained loads.

The comparison favors the lowest modeled bandwidth in this set;
it does not identify a four-result physical limit. In particular,
the six-result generator produced the fastest line-contained
seven-word reduction even though its own forecast was too low.

`bin/accelerando validate cascade --table` exits 1.
