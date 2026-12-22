# XOR on 4,096 rows

[Freeze](https://github.com/forever-and-ever/accelerando/commit/8edb5bb2b4698ee3e1b1c9510ce97e9ed5eafcea) · [protocol](../../semantics.md#wide-caller-experiment) · [worker](../../calibration/tandem/)

Gross cycles per direct call. Each entry is the median of 16
placement medians on one fresh Graviton5 c9g.medium.

| Launch | Mixed | Clang | Clang unrolled | Dense |
|---|---:|---:|---:|---:|
| a | 29.15 | 28.35 | 28.17 | 36.25 |
| b | 29.17 | 28.37 | 28.30 | 36.24 |
| c | 29.20 | 28.38 | 28.30 | 36.36 |

The 96-instruction mixed code never beat all three controls. All
48 mixed medians missed the 1.20× interval forecast; the worst was
1.374×. None fell below 64/3. The individual 28-tick schedule and
the 30, 30, 31 responses at peak rate are model results. Timing a
whole batch cannot recover those per-call quantities.

Rotating through two blocks instead of one never added 5% in
48 comparisons. The twelve-line effect seen in [short loops](../recency/)
did not transfer. Choosing the next block from the last output word
cost more than ordinary rotation in 47/48 comparisons.

Use `bin/accelerando validate xor4096 --table` to replay all launch,
method, layout and dependency combinations.
