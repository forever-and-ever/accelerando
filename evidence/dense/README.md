# Dense calls on Graviton5

[Freeze](https://github.com/forever-and-ever/accelerando/commit/0e6f9892981e57c5ff18cc200e767d7156f0f0ef) · [protocol](../../semantics.md#dense-caller-experiment) · [worker](../../calibration/dense/) · [controls](../../calibration/dense/control.c)

Medians per direct call, 8 KiB page-aligned XOR. Each row comes from
a fresh single-vCPU c9g.medium. Ratios are control cycles / mask cycles.

| Launch | Cycles | ns | Plain | Fastest of five |
|---|---:|---:|---:|---:|
| a | 410.24 | 125.11 | 1.321× | 1.123× |
| b | 414.18 | 125.89 | 1.284× | 1.087× |
| c | 410.90 | 125.34 | 1.293× | 1.118× |

The primary 10% speed test passed in both cycles and ns. All 12
page-aligned medians across the four operations beat every control.
For the 72 placements and operations with line-contained store pairs,
all beat plain C but only 26 beat every control. The stronger 5%
test failed. With split store pairs all 24 lost to plain C.

All 96 exceeded 1.2 times the model interval; the worst was 1.960×.
The 1.1 target for page-aligned XOR also failed. No median came
in below the model floor. The 192 MiB streaming diagnostic took
2,824–2,988 cycles versus 1,606–1,677 for plain C. Keep the
sequential loop for streaming data.

Use `bin/accelerando validate mask --table` to regenerate the gross
comparisons. The TSVs also contain all in-place and working-set
diagnostics. In the short XOR diagnostic, 49.6–50.6% of the witness
batches took under 400 cycles per call. Selecting a winner on short
bursts can change the conclusion.
