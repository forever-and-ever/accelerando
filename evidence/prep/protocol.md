# Graviton5 · prep64 · confirmation

Lock the 140-byte two-row reference even if a rival wins. Three new
`c9g.medium` guests, one vCPU each. Six shuffled rounds per layout on
each guest, 131072 calls per arm per round, after 81920 warmup calls.
No discarded rounds or baseline subtraction. Reject failed execution,
multiplexing, missing cells and incorrect results. Preserve failed runs.

Primary: pitch 64, byte offset 0. Two aligned hot sources alternate into
the same aligned temporary. The first low output byte of every 16-byte
sector changes and remains nonzero on each transition. Gross user cycles
and monotonic elapsed nanoseconds include the indirect call loop. Sum
times and calls within each guest and layout; speedup is reference time
divided by rival time. Report each guest separately. Count a defeat only
if the **same** rival exceeds 1.10× on both clocks on all three guests.
A failure to beat the reference is not an upper bound.

Two separate predictions:

* **Rate test.** Reference ≤270 user cycles per call on each guest.
  This is needed for the proposed 2.08-patch conditional argument.
* **Clock test.** cast-v1 predicts 256 ticks per independent call for
  the reference, group1/4/8 and first/odd/even/split. Compare *directly*
  to gross cycles. The last four replace one, alternating or all paired
  stores by singles at identical addresses. cast-v1 normalizes these to
  the same graph. First, odd and even are unmeasured partial splits;
  all-single forms have appeared in exploration. Use the worst ratio
  in either direction over all eight predictions and all guests at
  primary layout. Fail above 1.20×. Only the reference is certified.

Controls: real dav1d 1.5.3 regular I8MM and bilinear NEON callbacks,
specialized Clang loop, dispatch guard, full unrolling (sheet), delayed
stores (trail), mixed scalar/vector work (lace and clot). Other layouts
test sensitivity only: aligned pitches 128, 1920 and 3840, offset 13
at pitch 1920, and 1024 moving windows through two 1080p planes.
The last uses a table of pointers and makes no stress guarantee.
None is an end-to-end decoder workload.

Worker: Clang 23.1.7, SHA-256
`fc995c54ef8c19015b6343557fdeed94a22f7e65888ddf5ead57a0ca33aba70a`.
Callback SHA-256
`3912f8a936c25b4f9c08ba7bb5d1f99bdc8ab221a27a5941ba2f18266e3f05ec`.
The pilot (`p0`) predates this protocol. It is not a confirmation guest.
