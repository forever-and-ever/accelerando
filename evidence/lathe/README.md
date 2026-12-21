# Lathe · Zen 2

[Model and protocol](../../semantics.md#lathe) · frozen at `4c8c4b2`.
Three runs on one Ryzen 9 3900XT. Cycles and instructions from a
pinned user PMU group. 8 KiB of hot aligned output. Gross per-call
medians of 27 rounds; each round shuffles all 180 arms.

| Function | Model interval | Instructions | Measured cycles (min / median / max) |
|---|---:|---:|---:|
| Lathe | 256 | 770 | 258.59 / 258.60 / 270.61 |
| Clang 23.1.7, znver2, fixed size | 256½ | 708 | 259.59 / 259.60 / 279.79 |

The same Lean decoder checks the 12 pairs of functions including
the compiler's alignment NOP, loop back edge and RET. With a separate
indexed address port both intervals are 256. That makes 62 fewer
instructions decisive in their pairwise tie-break. No minimum
instruction count is claimed. In the primary model an extra stack read
every call costs half a cycle because indexed stores occupy the other
load-capable slots. The proof fits two calls into 513 ticks.

Lathe beat the faster of Clang's dynamic and fixed znver2 controls
in both cycles and wall time 20/36 times. Median gains: 1.0039× and
1.0028×. Against the faster generic x86-64 build it won 36/36 with a
median wall gain of 3.39×. Enable AVX2 before attributing that to
assembly. The same CPU and calibrated code were used throughout;
these are not independent hardware replications.

## Port test

Add independent scalar loads to a four-store turn. Compare a nonzero
store index against base-only addressing. The alternative with no
sharing predicts 1.0 throughout.

| Loads | Shared-port ratio | Observed cycles ratio, min / median / max |
|---:|---:|---:|
| 0 | 1.000 | 0.9251 / 1.0039 / 1.0831 |
| 1 | 1.125 | 1.0710 / 1.1298 / 1.1544 |
| 2 | 1.250 | 1.1881 / 1.2431 / 1.3190 |
| 3 | 1.375 | 1.3602 / 1.3614 / 1.4522 |
| 4 | 1.500 | 1.3614 / 1.4199 / 1.4583 |

All 432 gross forecasts were within 1.20× (worst 1.1078×).
All 432 instruction invoices reconciled to 2% with the caller.
**The primary contrast failed** for signed 16→64 in all three
runs: the largest error factor was 1.1018 against a 1.10 cutoff.
The direction of the load effect is clear; the measurements do not
resolve a half-cycle difference or test the fresh-input deadline.

## Replay

```sh
bin/accelerando certify lathe --json
bin/accelerando validate lathe --table
bin/accelerando probe lathe --target zen2 worker
# On a single pinned timing CPU with user perf counters:
./worker > matched.tsv
bin/accelerando certify lathe --elf worker
bin/accelerando validate lathe --samples matched.tsv
```

Validation exits nonzero on the recorded contrast failure. Certification
uses the linked assembly and the measured Clang bytes in `clang.json`.
Probe generation requires the original compiler and matching worker.
The `--elf` check compares every recognized sized symbol in an unstripped
linked x86-64 ELF. The member ending in `_znhard` requires exactly
8192 output bytes; it ignores the length argument.
