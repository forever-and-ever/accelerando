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
