# Cross-generation calibration

The same two AArch64 executables ran on c7g.medium, c8g.medium
and c9g.medium (one launch per executable per generation).

- `ash*-a`: [mixture grid](../../calibration/transfer/anchor.S), 501 arms.
- `lapse*`: [store runs](../../tools/transfer.py), 376 arms.
  The first letter is f (fill) or z (load with LD1D before writing).
  The pilot that suggested this sweep varied store spacing on V3.

Each compressed TSV starts with CNTFRQ in Hz and the vector length
in bytes, then one row per round and arm. Cycle and instruction
counts are totals, not rates. [Protocol](../../semantics.md#transfer-panel).
The fits use these panels; neither contains the HVA pattern function
or an extending load under test.

The [transfer panel](../../semantics.md#three-generation-transfer)
uses one fixed executable on nine fresh guests. Each column gives the
three launch counts. The two clocks predict 240 functions; each also
predicts the paired/split ratio for 96 matched cases.

| Guest | Frozen >1.20× | Ratio >1.04× | Calibrated >1.20× | Ratio >1.04× |
|---|---|---|---|---|
| c7g | 192/192/192 | 96/96/96 | 64/64/64 | 48/48/48 |
| c8g | 144/144/143 | 96/96/96 | 0/0/0 | 47/33/38 |
| c9g | 27/25/27 | 15/17/19 | 0/0/0 | 14/3/19 |

At group size eight the predicted winner beat the other form by
at least 10% on both clocks in 108/108 comparisons. Against all
three independent controls it cleared the same margin just twice.
[`./check`](../../tools/portstudy.py) binds all 48 full-vector
functions to their proofs and replays all nine launches.
The [separate crossing panel](breach.json) is a forecast only.
