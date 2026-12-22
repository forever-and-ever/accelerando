# Same instructions, different cost

One AArch64 function per word over P (one paired store) and S
(two individual stores). Both write 32 bytes and advance X0.
Pass two 128-bit vectors by value and a 16-byte aligned destination.
For a fixed N the 2ᴺ functions differ only in their choice at each
cell. They write the same N copies and return.

[Freeze](freeze.json) at [a6c779a](https://github.com/forever-and-ever/accelerando/commit/a6c779a).
[Calibration](../transfer/) supplied a recovery depth H in units
of S cells, not time. The certificate prices every order, not
just the 161 functions on the panel. It prices neither the caller
nor physical wall time. The observations include both caller and
callee. No overhead subtraction.

## Test

All nine launches ran the same binary. Each median is over 27
shuffled rounds of 8192 calls after 384 warmups. Alternate a
pattern and its complement on one hot 8 KiB destination. Read
each row as [totals](../../calibration/schedule/trials.h).
Compare to the exact independent-call interval, one model tick
per measured core cycle. Check retired counts including four
wrapper instructions per call. No count misses.

The block and drum functions in each contrast have identical
histograms of every consecutive instruction window through k,
counting overlap, offsets, registers, ADD and RET. They differ
in spacing. A common prediction within a factor 1.20 of both
measurements requires drum/block ≤ 1.44. No regression needed.

| Host | H | Primary (P count, gap) | k | Forecast | Block cycles | Drum cycles | Ratio | >1.10× errors | Worst factor |
|---|---:|---|---:|---|---:|---:|---:|---:|---:|
| c7g a | 16 | 16, 4 | 13 | 332 → 496 | 332.97 | 496.00 | 1.490 | 0 | 1.055 |
| c7g b | 16 | 16, 4 | 13 | 332 → 496 | 333.00 | 496.00 | 1.490 | 0 | 1.055 |
| c7g c | 16 | 16, 4 | 13 | 332 → 496 | 332.98 | 496.00 | 1.490 | 0 | 1.055 |
| c8g a | 22 | 11, 5 | 16 | 328 → 498 | 352.08 | 501.00 | **1.423** | 23 | 1.177 |
| c8g b | 22 | 11, 5 | 16 | 328 → 498 | 329.22 | 501.00 | 1.522 | 1 | 1.120 |
| c8g c | 22 | 11, 5 | 16 | 328 → 498 | 342.79 | 501.00 | 1.462 | 17 | 1.179 |
| c9g a | 24 | 10, 6 | 19 | 334 → 496 | 335.01 | 502.03 | 1.499 | 0 | 1.067 |
| c9g b | 24 | 10, 6 | 19 | 334 → 496 | 334.99 | 502.02 | 1.499 | 0 | 1.067 |
| c9g c | 24 | 10, 6 | 19 | 334 → 496 | 334.99 | 502.03 | 1.499 | 0 | 1.067 |

Zero of 1,449 forecasts missed 1.20×. Both stricter tests failed
on c8g: 41 missed 1.10× and one launch missed the preregistered
primary separation. The 54 contrasts per launch exceeded 1.44×
in 16/16/16, 14/29/19 and 32/32/32 cases respectively. Linked
bytes agree for one more window length than the original bet:
the preceding ADD is common as well. This last observation is
post hoc. Launches need not represent distinct physical hosts.

## Replay

```sh
bin/accelerando certify braid --json
bin/accelerando validate braid --table   # exits 1 on the stricter tests
bin/accelerando probe braid --target c9g.medium /tmp/braid
# On one pinned CPU with user perf counters:
/tmp/braid > /tmp/pattern.tsv
bin/accelerando validate braid --target c9g.medium --samples /tmp/pattern.tsv
bin/accelerando certify braid --elf /tmp/braid --panel drum_10_6
```

For an arbitrary word, emit and check three functions: the
all-pair optimum, that word, and a best permutation of the word.
A pure paired word needs only one symbol.

```sh
bin/accelerando emit braid --word PSSSPSSSPSSSPSSSPSSSPSSSPSSSPSSS /tmp/pattern.S
```

[Contract](../../semantics.md#braid) · [Model](../../Accelerando/Models/StoreMode.lean) · [Schedule](../../Accelerando/Results/Braid/Calendar.lean) · [Optimality](../../Accelerando/Results/Braid/Optimal.lean) · [Window theorem](../../Accelerando/Results/Braid/Spectrum.lean) · [Replay](../../tools/braidstudy.py)
