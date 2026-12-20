# Four line phases on Graviton5

[Trial design](../../semantics.md#address-selection-experiment) ·
[Signed freeze](https://github.com/forever-and-ever/accelerando/commit/72c07806027352e4b96c1ecfb3b2f0bf1e6cb37c) ·
[Reproduce](../../calibration/hot)

Three fresh c9g.medium launches. Each of the 336 cases has 27 batches
of 16,384 direct calls. For each case on each launch take the median,
including the caller. Never pool samples between machines. The arms and
landing sequence were chosen in pilot runs.

| Primary outcome | Minimum | Median | Maximum |
|---|---:|---:|---:|
| Selector cycles | 410.36 | 417.18 | 427.65 |
| Selector ns | 124.87 | 127.08 | 130.39 |
| Cycles ÷ model interval | 1.202 | 1.222 | 1.253 |
| Plain C ÷ selector, cycles | 1.249 | 1.305 | 1.335 |
| Fastest C ÷ selector, cycles | 1.067 | 1.088 | 1.122 |
| Fastest C ÷ selector, ns | 1.066 | 1.086 | 1.121 |
| Best fixed arm ÷ selector, summed cycles | 1.025 | 1.029 | 1.034 |

The last row compares 12 operation/launch pairs over equally weighted
phases. The other rows compare 48 cells: four phases × four operations
× three launches. Higher ratios mean faster selector except against the
model, whose 1.20× target failed in all 48 cells. The timed hot caller
and the ideal independent-call schedule are different workloads.

### What the selector buys

Median of 12 gross cycle medians per phase. Each column uses the same
code at all four layouts. `skip` jumps over the landing NOPs without
moving the loops. Bold marks the selected arm.

| Phase | Selector | Skip | Arm 0 | Arm 1 | Arm 2 | Arm 3 |
|---|---:|---:|---:|---:|---:|---:|
| 00 | 410.9 | 410.2 | **410.1** | 420.9 | 421.0 | 457.7 |
| 01 | 417.9 | 445.6 | 441.3 | **417.1** | 417.7 | 454.8 |
| 10 | 423.9 | 424.9 | 456.5 | 441.6 | **424.8** | 454.4 |
| 11 | 416.9 | 419.2 | 465.5 | 478.6 | 455.2 | **414.0** |

The selected arm was the fastest standalone arm in 44 of 48 cases.
The model assigns every arm the same optimal interval. It does not
justify the selection or explain the effect of the two NOPs.

### Other layouts

* Reversing bit 6 on all pointers preserved the XOR win over every C
  control in 12/12 cases.
* Moving off 64-byte alignment lost to the best C loop in 12/12 XOR
  cases. Worst ratio 0.780.
* Changing phases on each call beat all six C controls in 12/12 cases,
  by 3.7–4.1% in cycles. The fastest single arm was within 0.4% of the
  selector in every case.

The comparison covers hot repeated buffers, not cold or streaming
traffic. See also the [fixed-order streaming losses](../dense).
