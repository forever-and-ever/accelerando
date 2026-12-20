# Word folds: latency and independent rate

[Protocol](../../semantics.md#fold-caller-experiment) ·
[Probe](../../calibration/fold/) ·
[Freeze](https://github.com/forever-and-ever/accelerando/commit/d282bc93d44331ea128f4456a920547ad9b3a58f)

Each entry is the range of whole-call median cycles on the dependent
ring: three Graviton5 c9g.medium launches × two operations × eight
positions per length. Clang 23.1.7, -O3 -mcpu=neoverse-v3; scalar adds
-fno-vectorize -fno-slp-vectorize. The callable TBNZ selects an aligned
pair for any legal pointer.

| Words | Both clocks | Selected | Clang | Clang scalar |
|---:|---:|---:|---:|---:|
| 8 | 8 | 8.76–9.42 | 15.67–19.23 | 10.00–11.67 |
| 12 | 9 | 9.99–10.52 | 17.62–22.27 | 11.75–15.02 |
| 16 | 10 | 11.27–12.15 | 18.72–23.04 | 12.90–15.61 |

Use the smaller speedup in cycles and nanoseconds for each matched
comparison. The selected function beat both compiler configurations
in all 144 cases. It cleared 1.30× over vectorizing Clang everywhere
(1.579–2.218×), but only 129 cleared 1.10× over scalar Clang
(1.060–1.494×). It also won all 18 varying-offset rings. With
independent calls **vectorizing Clang won all 144**.

| Implementation | Over 1.20× | Worst error factor |
|---|---:|---:|
| Selected | 3/144 | 1.215 |
| Same arithmetic, fixed even arm | 39/144 | 1.507 |
| All paired loads | 96/144 | 1.520 |
| Clang scalar | 42/144 | 1.365 |

The causal policy overestimates the value of unaligned pairs. It gives
the same price to the selected function, the fixed arm and the all-pair
tree at each length. The arms were selected in pilot experiments; the
replications test new instances, not new algorithms. No clock price is
assigned to vectorizing Clang. `bin/accelerando validate fold --table`
exits 1 for the failed targets.
