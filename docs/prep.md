# AV1 predictor preparation

One Linux AArch64 function, two timing models.
The [contract](../semantics.md#av1-compound-prediction--prep64) is for
the 8-bit unscaled temporary callback, not interpolation or a whole decoder.

| Question | Answer |
|---|---|
| Can a correct algorithm sustain fewer than 256 ticks? | No, under cast-v1 and the write projection. |
| What if reading and forming new payloads also costs time? | The all-paired optimum is 288 ticks at the nominal kiln-v1 tariff. |
| Is a modeled optimum safe from a 10% defeat on Graviton5? | No. A tied pair differed by 33% in blocks per second. |
| Can inserting dead vector work help? | Yes. In the slower loop, 256 unused shifts saved 65–70 cycles. |

## Check the code

Use the [replay dependencies](../README.md#replay) on x86-64 Linux.
No hosted service or decoder source is needed for proof replay.

```sh
bin/accelerando certify prep --json
bin/accelerando certify prep --elf /path/to/unstripped-aarch64-elf
./check
```

The ELF check requires the sized symbol `accelerando_prep64`. Full
replay also assembles all 256 two-row bodies, checks their linked bytes
in Lean, verifies both crossover layouts, checks evidence digests,
recomputes the selection and checks the counter inequalities. The
assembly and measurement tools are not oracles for the lower bound.

### Replacement sketch

In dav1d [1.5.3](https://github.com/videolan/dav1d/tree/b546257f770768b2c88258c533da38b91a06f737),
`src/recon_tmpl.c:987` calls `mc.mct[filter_2d]` for unscaled temporaries.
For zero fractional phases, the [C path](https://github.com/videolan/dav1d/blob/b546257f770768b2c88258c533da38b91a06f737/src/mc_tmpl.c#L39-L75)
stores the unsigned byte shifted by four with zero bias. All 256
values fit in a signed halfword. On the regular and bilinear slots
the specialized function returns precisely this array at the original
destination. `src/internal.h:405` aligns the scratch union to 64 bytes;
both planes start at a multiple of 64.

Compile [prep.S](../kernels/prep/prep.S) once, without `PREP_CONTROLS`.
Include [prep.h](../kernels/prep/prep.h). At that call site, in an
8-bit AArch64 build with Advanced SIMD, NEP clear and no mandatory
BTI landing pad at the callback:

```c
prep_fn *next = prep_select(f->dsp->mc.mct[filter_2d], dst16,
                            ref_stride, w, h, mx, my);
next(dst16, ref, ref_stride, w, h, mx, my);
```

Use the original pixel dimensions and phase arguments **after** plane
subsampling. The caller owes disjoint, in-bounds buffers, including the
full pitched source extent. Only 64 bytes per row need be readable.
Keep the original slot for ineligible calls. Do not intercept high bit
depth, scaled or warped prediction. The measured guard wraps a single
regular slot; it is tested against assembly including fractional phases.
Its C code is outside the byte proof. Retest in the actual decoder:
the hot benefit disappeared on moving windows.

## Follow the proof

1. [Shove](../Accelerando/ISA/AArch64/Shove.lean) encodes and evaluates
   the instruction subset used by the witnesses. [Custody](../Accelerando/Results/Prep/Custody.lean)
   tracks the origin and destination of every lane in a lap.
   [Machine](../Accelerando/Results/Prep/Machine.lean) proves loop
   execution, byte permissions, return and preserved state for arbitrary
   legal calls. The [function proof](../Accelerando/Results/Prep/Function.lean)
   checks all eight store decisions independently of the image contents.
2. [Optimal](../Accelerando/Results/Prep/Optimal.lean) binds this path
   to a [joint calendar](../Accelerando/Results/Prep/Calendar.lean).
   Sustained interval 256, drain 9 once, ordered dispatch and at most
   100 normalized operations in flight with fixed retirement age 10.
   At arbitrary sorted releases the causal calendar is at most nine
   ticks behind a clairvoyant rival on any complete prefix.
3. [Limit](../Accelerando/Results/Prep/Limit.lean) uses one old
   destination that forces every byte to change, for **every** source.
   It never enumerates rival programs. Each must implement the public
   contract and account for every changed sector. Even grouping arbitrary
   sets of sixteen changed bytes cannot reduce the 512 payments.
4. [Stamp](../Accelerando/Results/Prep/Stamp.lean) forces 256 reads and
   512 pairwise distinct output payloads on the same input. Only the
   source pixels and old output are fixed; row gaps and all other
   public memory are arbitrary.
   [Charge](../Accelerando/Results/Prep/Charge.lean) permits partial stores
   and free reuse of minted values. A sector written only once needs
   a payload; otherwise it pays at least twice. With loads priced at
   one, payloads and touches at two, the bill is at least
   `256 + 2 × (512 + 512) = 2304`. [Furnace](../Accelerando/Schedule/Furnace.lean)
   spaces out a joint schedule at any refill up to the peak.
   [Heat](../Accelerando/Results/Prep/Heat.lean) proves a matching
   sustained slope. At eight points per tick a batch of n calls takes
   at least 288n − 1 ticks in the worst case and the all-paired
   program takes at most 288n + 10. No per-call reset.
   This is a second model, fitted after seeing the first failures.
   [Receipt](../Accelerando/Results/Prep/Receipt.lean) connects both
   proofs to the same executable body. The [form law](../Accelerando/Results/Prep/Form.lean)
   charges each split site 64 extra points over a full call. That
   separates split forms from the paired optimum but still gives
   identical totals for every arrangement with the same split count.
5. [Collision](../Accelerando/Results/Prep/Collision.lean) rules out a
   common 1.14× cycle prediction for masks 55 and c6 on the replayed
   crossover totals. The estimator may use the entire cast-v1 trace and
   any order-insensitive statistic on the instruction list with store
   offsets erased.
6. [Monotone pricing](../Accelerando/Validation/Collision.lean) fails
   even without collapsing two traces. Across three fresh guests, two
   offsets and two insertion positions, the slower mask c6 improved
   by more than 1.07² on both clocks with eight unused shifts per lap.
   [Padding](../Accelerando/Results/Prep/Padding.lean) proves the three
   linked functions correct, checks that nothing reads the additional
   results, and recovers the original trace by deletion and branch
   relocation. Check the integer inequalities on raw totals with `./check`.
   The 1.07 and 1.14 bounds describe the observations retrospectively.

The assumed links are the adequacy of the A64 semantics and ABI projection,
the accounting of other instructions, and the provenance of the counters.
Independent-call calendars do not prove a rate for dependent calls.
A repeated-buffer measurement does not establish the physical limits
of the machine.

## Reproduce the measurements

```sh
bin/accelerando probe prep --target neoverse-v3 --dav1d /path/to/dav1d panel.elf
bin/accelerando probe prep --target neoverse-v3 --cohort teeth teeth.elf
bin/accelerando validate prep --table
bin/accelerando validate prep --cohort teeth
bin/accelerando validate prep --cohort cross
bin/accelerando validate prep --cohort cut
```

Use a new output pathname. `panel` and `pressure` build the upstream
assembly from pinned inputs under dav1d’s BSD license. `teeth`,
`cross`, `reverse` and `cut` need only this checkout. The measured build used
Clang and LLD 23.1.7. Run the resulting static program as a non-root
user on an isolated Linux Graviton5 core with a single-CPU affinity
mask, 4 KiB pages, 128-bit SVE and access to pinned user cycles and
instructions. Capture stdout to a TSV. Use the corresponding
`validate prep --cohort NAME --samples FILE` to score a new guest.

| Panel | How to read it |
|---|---|
| [Confirmation](../evidence/prep/protocol.md) | Both the ≤270 reference target and the 1.20× cast-v1 target failed. At pitch 1920, the delayed-store rival cleared both 10% tests on two guests, not three. |
| [Pressure](../evidence/prep/pressure.md) | Independent adds and shifts took 296 cycles, below the proposed shared-issue floor of 390. Synthetic probes are excluded from rankings. |
| [Sweep](../evidence/prep/teeth.md) | The 288 forecast passed on the reference. Work-only estimates for the 251 unseen masks missed by up to 1.60×. They are not certified execution times. |
| [Crossover](../evidence/prep/cross.md) | 128 same-guest comparisons and 128 address-matched comparisons across guests. The selected pair was fixed before these launches. |
| [Isolation](../evidence/prep/cut.md) | The c6 − 55 gap survives detaching the shifts, even with no loop loads. It vanishes with integer adds in place of shifts or with stores alone. The 7f − ff gap does not vanish and reverses with eight extra adds per lap. |

`validate` returns nonzero on `panel`, `teeth` and `cut`. The last requires
the prediction to hold for both contrasts. `check` requires the recorded
misses to reproduce. The [pooled CSV](../site/data/prep.csv) sums all
windows of each cell. In the panel, `frame` denotes 1024 moving windows;
in the sweep, names are decimal masks; in the crossover they are slot
indices; in the isolation test they index the protocol table. Raw windows,
guest metadata and hashes are in [evidence/prep](../evidence/prep).
