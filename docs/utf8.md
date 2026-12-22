# UTF-8 validation

[Consumer](../crates/utf8/) · [Contract](../semantics.md#utf-8-validity) · [Proofs](../Accelerando/Results/Utf8/) · [Measurements](../evidence/utf8/)

Return whether a byte slice is valid UTF-8. The four AVX2 entries are
correct for **all legal slice lengths and contents**. Three timing
results below give exact sustained optima in different models. On the
test CPU, a key assumption about memory throughput failed.

## Replace a caller

Add `accelerando-utf8` as a path dependency on `crates/utf8` in a
verified checkout. Use `accelerando_utf8::is_valid` for a boolean or
`accelerando_utf8::basic::from_utf8` to borrow the original bytes as
a string. The latter has its own error type. Use
`accelerando_utf8::from_utf8` for the standard error and position; it
reruns the standard check on rejection. No dependencies or padding.

For example, [the Arrow experiment](../tools/column.py) changes one
expression in `arrow-data` 60.2.0's `utf8_span`:

```diff
-std::str::from_utf8(values.get(first..last)?).ok()?
+accelerando_utf8::basic::from_utf8(values.get(first..last)?).ok()?
```

Both paths use checked slicing, accept exactly the same language and
borrow exactly the selected span. The caller discards the error.
It still checks row boundaries and runs its own diagnostic path.
A valid concatenation alone does not make every row valid.

On Linux x86-64 the default build checks AVX2 at runtime. Below
32 bytes Rust accepts ASCII directly and otherwise delegates to
`core`. Without usable AVX2 it uses `core` for longer inputs too.

| Validating entry | Default | Dense option |
|---|---|---|
| `accelerando_utf8_auto` | 32 B to <32 MiB | 32 to 127 B |
| `accelerando_utf8` | internal fallback | 128 B to <32 KiB |
| `accelerando_utf8_brake` | ≥32 MiB | ≥32 KiB |

The automatic entry scans 512-byte ASCII blocks. Its non-ASCII escape,
`accelerando_utf8_mosaic`, alternates 128-byte probes and 256-byte
validation passes. A probe includes predecessor signs: a scalar can
straddle the start of an otherwise ASCII group. The checkpointed
entry (`brake`) scans from two positions and can reject before reaching
the earliest error. Try the dense option when high bytes are frequent.

## What was minimized

A tick is a unit of [weir-v1](../semantics.md#zen-2--weir-v1). All
three clocks charge setup, dynamically executed instructions, register
dependencies, execution resources, retirement and return. The boundary
is the System V callee, not Rust feature detection or Arrow.

For n independent calls ready together, the proof exhibits a schedule
costing at most nT plus a fixed fill and drain. It rules out **every**
lower sustained T, even with arbitrary constant startup. This permits
overlap. It does not imply that one blocking call costs T.

| Entry and input | Additional assumptions | Exact T per call |
|---|---|---|
| [Automatic, ASCII](../Accelerando/Results/Utf8/Hot.lean) | 512m bytes, m ≥ 1, aligned 32; hot input and independent unknown return words | 8m + ½ |
| [Automatic, mixed](../Accelerando/Results/Utf8/Mosaic/Rates.lean) | Valid, N physical lines, profile below; circular sequential supply, perfect control prediction, offline schedule | sN |
| [Checkpointed, H12](../Accelerando/Results/Utf8/Brake/Market.lean) | 64q bytes, q ≥ 512, aligned 64; fresh input, line price σ ≥ 8 and transit τ ≤ 11σ | qσ |

On the hot ASCII domain a single call is within 1.10× of the optimum
from 8704 bytes. For the checkpointed entry take σ as the largest
ratio of hold time to channel count over all resources needed per fill.
The last row applies on each valid stream **and** in the worst case
over all contents. H12 is the lead in pairs of lines. The compiler
can link the same streaming entry into a different dispatcher:
[`Mosaic.release`](../Accelerando/Results/Utf8/Mosaic/Release.lean)
proves equality of executed batch traces on legal entries.

### Who can compete?

No instruction search or SIMD vocabulary restriction. The lower
bound grants arbitrary computation, fusion, access order and retention
subject to the specified information and service limits. Correctness
on malformed inputs matters even when only valid strings are priced:
replace any byte of an accepted string with FF. If the corresponding
observation was absent, that run could not distinguish the two answers.
On the hot path the caller can also change the return word independently.

[`Port.replays`](../Accelerando/Bounds/Exposure.lean) derives this replay
property for interleaved memory machines from local accounting of
initial cells, including across spills and overwrites. To challenge
the bound, check the bridge: are all input observations charged, are
calls independent, and is control or caller state carrying extra
information? A cached validity bit, a producer validating as it
writes, or a shared buffer counted twice changes the problem. The
decoder proves the witness, not a complete model of every x86
instruction or of undisclosed hardware channels.

### Buffered service · level 6

An autonomous engine supplies a 64-byte line every s ticks in order.
Each line remains available through W slots. The schedule must issue
both halves of a split load before their respective evictions. Rivals
receive the same cumulative bandwidth, in any order, without eviction.

A [potential](../Accelerando/Results/Utf8/Mosaic/Bursts.lean) tracks
work falling behind supply. Fast spans repay slow bursts. The
[admission scan](../Accelerando/Results/Utf8/Mosaic/Gauge.lean)
computes the least peak B for a sufficient set of inequalities.
With s an integer ≥2 (≥3 unless aligned 32), require
N ≥ 4(B+226) and (W−33)s ≥ 2(B+226). Pay initial transit plus
32s+B+245 ticks once per batch. The scan's first qualifying s is
neither a measured bandwidth nor a proof that smaller s is impossible.

[Concrete instance](../Accelerando/Results/Utf8/Mosaic/Island.lean):
128 KiB, offset 13 in a line, 48 copies of é then 4000 spaces every
4 KiB. At s=4, W=179 and initial transit 12, N=2049. The exact
sustained price is 8196 ticks, with at most 450 extra once.
With no density restriction, s=21 suffices given enough lines and room.

### Checkpointed service · level 7

The [controller](../Accelerando/Results/Utf8/Brake/Tight.lean) sees
public layouts, service openings and resolved failed checkpoints.
It predicts continuation, pays for speculative work and abandoned
requests, and drains before restart. It cannot see later results.
The clock assumes immediate suppression on a failure signal. The
rival need not follow that policy.

[Same throughput, different winner](../Accelerando/Results/Utf8/Mosaic/Transit.lean):
repeat the accent page for 32 MiB, aligned 64. Both models supply one
line per ten ticks and have a seven-tick issue lane.

* Ten channels held 100 ticks: H12 meets the sustained floor of
  5,242,880 ticks per call plus at most 230 once. Even one call is
  within 0.01% of the floor.
* 32 channels held 320 ticks: a checked H28 schedule beats **every**
  H12 schedule in the explicit-request model by over 10% at 150
  reorder entries, over 5% at 224. H12 is outside its rate domain.

These are closed Lean examples. A real prefetcher can request data
without an explicit hint. The recorded short-lead timings violate
the proposed long-transit model's floor.

### Mixtures

The [H12 bound](../Accelerando/Results/Utf8/Brake/Market.lean) allows
arbitrary malformed inputs at up to 5% of rival-priced line volume
and no service disadvantage, under its stated schedule conditions.
It gives at most 1.10× total rival time even giving the rival every
rejection for free. At ≥64 KiB mean batch size weighted by rival price
and ≤2% rejected volume it tolerates a 5% price disadvantage.
For [single-line faults](../Accelerando/Results/Utf8/Brake/Debits.lean),
a separate bound uses the skew of the fault-location prior.

In the buffered game the [sharp comparison](../Accelerando/Results/Utf8/Mosaic/Rates.lean)
on accepted streams is bounded cumulative price deficit. For a 10:11
comparison the witness's service time times ten may exceed the rival's
times eleven by at most a constant independent of n. A persistent
larger gap cannot be repaired by changing startup cost.

## Evidence on Ryzen 9 3900XT

[Whole-array holdout](../evidence/utf8/islands.json): 13 unused files
from four packages, split into rows at line endings. Some source
families overlap development data. Two offsets (0 and 13), reused
buffers, 15 shuffled rounds, two launches in opposite case order.
Time `ArrayData::try_new` through drop on existing buffers. Take the
median paired elapsed-time ratio per case, then the geometric mean
over 26 cases. Smaller is better.

| Candidate time / control time | First | Reverse | Wins |
|---|---:|---:|---:|
| Stock Arrow | 0.4768 | 0.4761 | 26, 26 |
| simdutf8 0.1.5 basic | 0.9135 | 0.9145 | 25, 25 |
| simdutf 9.3.3 | 0.9429 | 0.9441 | 22, 22 |
| Prior H12 dispatcher | 0.9114 | 0.9124 | 16, 14 |

**Changing the mix.** Independently take our slower launch median
and each control's faster one per case. On that table, total
constructor time is at least 5% lower than basic for *every* mix in
which no case occurs more than five times as often as any other.
At 6:1, give both offsets of `gtfs-mbta-stop-times`, `voc_en`,
`voc_it` and `voc_pt` six times the frequency of each other case.
Savings fall to 4.66%. The no-slowdown boundary is 128:1 among
integer ratios. [Lean checks the median ranks](../calibration/utf8/Mixture.lean)
and [both directions of the test](../Accelerando/Core/Robust.lean).
This is sensitivity analysis of recorded times, not a confidence
interval or a population sample.

**Streaming choice.** The [lead test](../evidence/utf8/relay.json)
used 72 MiB synthetic Arrow columns with zero, one or two concurrent
readers. H12 took 0.9698 and 0.9726 times H28’s time in the two
weighted sweeps. Its worst loss to another lead was 7.78%.
The trial used the earlier dispatcher; the streaming entry has the
same executed traces in the current image.

**Where it fails.** The [burst test](../evidence/utf8/reflux.json)
held high-byte volume fixed while changing clustering. At W=256
and 512, respectively 6 and 9 of 20 cells qualified in each launch.
All qualified cells were within 1.20× of a single-front reader;
6 and 7 missed 1.10× against the best reader. On reused 24 MiB
buffers four or eight fronts beat a single front by 1.22–1.30× in
throughput. The validator used up to 1.40× the best reader’s cycles.
XOR readers do not validate strings; this falsifies a bandwidth
extrapolation, not the time theorem. On irregular 2 MiB bursts the
adaptive validator took 1.19–1.22× the prior dispatcher's time.

The 128 KiB example cost 2.60 cycles/line here versus 2.02 for the
sequential reader. The latter is below four cycles/line, so the
example missed the threshold for hardware comparison. The earlier aligned
hot ASCII control (8, 16 and 20 KiB) was within 1.10× of its modeled
rate. The [random-chain calibration](../semantics.md#first-hardware-test-weir-v1)
missed streaming costs by up to 2.81×.

## Replay

```sh
bin/accelerando certify utf8 --scope function --json
bin/accelerando certify utf8 --elf UNSTRIPPED_ELF --export-query NEW_DIRECTORY
bin/accelerando gauge FILE --room 256 --offset 13 --table
bin/accelerando validate utf8 --cohort islands --table
bin/accelerando validate utf8 --cohort relay
bin/accelerando validate utf8 --cohort reflux --table  # expected exit 1
```

The receipt binds the 3195-byte image, including constants, to the
checked instruction encoding. The optional ELF check verifies the
linked bytes and symbol layout. Match the image digest as well as the
entry name: earlier images also have certificates. Check that the caller
reaches the intended entry. Dispatch code and the Rust borrow are
outside the machine theorem.

[Lean reduces](../Accelerando/Results/Utf8/Solver.lean) the packed
lane identity to one 1148-variable, 2781-clause CNF. The extra trust
step is native evaluation of Lean's LRAT checker on that query and
proof. The exported files are `utf8.cnf` and `utf8.lrat`.
`z3 -dimacs utf8.cnf` independently checks unsatisfiability.
[Eight mask bits are necessary](../Accelerando/Results/Utf8/Planes.lean)
within the stated table factorization, not for arbitrary programs.

`validate` scores recordings. For new measurements, build a worker
with `bin/accelerando probe utf8 --target zen2 --cohort islands NEW_ELF`.
It uses Rust 1.100.1, system simdutf, [pinned archives](../tools/islands.py)
in Cargo's cache and the frozen [Arrow build](../tools/column.py).
Run once without arguments and once with `reverse` on an isolated core
with user performance counters. Concatenate both TSVs, including both
headers, and pass the file to `validate` with `--samples`. The same
procedure applies to `reflux`. The mix proof uses the archived panel.
