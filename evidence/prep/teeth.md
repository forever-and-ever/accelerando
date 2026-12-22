# How much information does the store order carry?

A separate experiment after the cast-v1 and shared issue misses. One
two-row loop has eight STP Q sites. Bit i of the mask replaces site i
by two consecutive STR Qs; all other instructions are unchanged except
the relocated branch. Try **all 256 masks**, crossed with page offsets
0 and 1024 for the second source. Use the same ELF on three fresh
c9g.medium guests. 16,384 warmup
calls, 32,768 timed, seven shuffled rounds. Pool raw counts per arm,
offset and guest. No subtraction. Check every result before timing and
the last block afterwards; reject multiplexing or missing windows.

Both 64-byte-pitch blocks have 512 distinct output sectors. The first
encodes each sector number with three base-eight digits in 0x11…0x18;
the second uses base six in 0x2a…0x2f. Each transition changes **every**
output byte to a nonzero value absent from both sources. Repeated data
tests a hot function, not secrecy, novelty across calls or cold memory.

* Freeze kiln-v1 prices at one point per read, two per newly formed
  payload, two per sector written, one extra per single. Admit eight
  points per tick and eight extra per interval. The new reference
  prediction is 288 (2304/8) ticks. Test 1.20× on both offsets and all
  three guests. Keep the old 256 forecast alongside it.
* For the split forms, compare the **work-only estimate**
  288 + 8 × popcount(mask) to pooled gross user cycles. Each split
  adds 64 singles per call. Test the worst two-sided factor against
  1.20× for the 251 unseen masks (exclude 0, 1, 85, 170, 255).
  A necessary bill need not give an attainable calendar.
* Can a pair matched on both normalized trace and instruction counts
  still differ by over 1.10× on both clocks, in the same direction on
  all three guests at one fixed offset? Search all equal-popcount pairs.
  Report the largest repeatable gap as a selection from this sweep.
* Compare mask zero at both offsets to test whether the second plane's
  placement explains the slower confirmation runs. This is a diagnosis;
  it cannot change the original three-guest verdict.

SHA-256 of the ELF:
`a93579bdd8e45c0a2c7da1d98ce4bb9790c39390cde333112fd8142dee009700`.
Concatenated symbols in mask order:
`90db366ca783cc282485f2e93bfe8d6e45b8dc1db494ebd493d107f09e6f50c6`.
