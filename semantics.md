# Page reconstruction

Recover a missing page of a five-member RAID-5 stripe. Four 4,096-byte
pages A, B, C and D survive. For every byte index i in [0,4096), write

    O[i] = A[i] xor B[i] xor C[i] xor D[i].

This covers rebuilding parity and any one data page. Contents are arbitrary,
including the initial output. No invariant relates the four surviving pages.

## x86-64 boundary

The machine is a single x86-64 user thread on Zen 2, AVX2 enabled. RDI points
to O; RSI, RDX, RCX and R8 point to A through D. The five page-aligned regions
are pairwise disjoint ordinary WB memory. All addresses through one past
each page are canonical without wrap. Only these pages are data operands;
only O is writable. No other entry state carries information about their
contents. Code is immutable and disjoint. A replacement must terminate by
falling through the region without a fault. It may clobber RAX, RDI, R9,
arithmetic flags and YMM0–3. Preserve all other caller state. Use no
external agents, observations of timing or nonarchitectural channels.

The entry and exit are labels inside an AVX region. Call, return,
transition cleanup and feature dispatch belong to the caller. Each
invocation must work on an independent stripe. No reuse of observations
between invocations. Price the entire dynamic region including setup and
loop control, in core cycles, on the worst legal input.

## AArch64 boundary

One little-endian EL0 thread with Advanced SIMD enabled. X0 points to
O; X1 through X4 point to A through D. Pass five pairwise disjoint
4,096-byte regions aligned to 4,096, normal write-back memory, valid
through the last byte with nonwrapping one-past addresses. Code is
immutable and disjoint. Read only these regions, write only O. No other
entry state encodes input contents. No external agents, timing or
nonarchitectural channels. Fall through without fault for all inputs,
including arbitrary old output. The region may clobber X0–X5, V0–V7,
V16–V31 and NZCV. Preserve other caller state. The AAPCS64 call and
`ret` are outside the region. Each invocation is independent; charge
all setup and loop control on the worst legal input.

## What optimal means

An implementation must satisfy the boundary on every input. The witness
has one finite trace, independent of the data. A certificate with endpoints
L and U exhibits such a correct witness costing U and proves L ≤ price(t)
for **every** trace t in its stated competitor class. Equality certifies
optimality. A pointwise increase on that class preserves the lower bound;
it preserves optimality if it leaves the witness price unchanged.

An optional secondary objective orders costs lexicographically.
Compare exact model prices first. Only equal prices compare the
secondary cost. A certificate from (c, L) to (c, U) means the witness
is optimal at price c and has a secondary certificate from L to U
against precisely the eligible traces at c. The witness must realize
both costs together. A certificate for c alone implies no secondary
bound.

For instruction count use the number of architectural instructions
executed inside the same region, including setup and every loop trip.
Count a fused pair of instructions twice and a single instruction
expanded into several model events once. Do not count static code
size, micro-operations or a measurement wrapper. A competitor
projection must justify its count separately from its traffic.

Each witness ISA is a projection: arguments name disjoint pages; offsets
are natural numbers checked against the page limits. x86 uses ZF from
CMP and 32-byte vectors. AArch64 uses Z from SUBS, a positive countdown
in X5 and pointwise XOR on 16-byte vectors. Q-register pairs transfer
two consecutive vectors, lower address first. Decode the complete
region, check the branch target and account
for every taken iteration and the final fallthrough. The decoder's
vocabulary does not restrict competitors.

### Competitor class

Flatten A through D to offsets 0 through 16,383. Fix all non-input state.
A list of observed keys determines an answer at x if every input agreeing
on those keys has the same answer. A key is essential at x if changing
only that observation can change the answer.

Admit any trace for which **some** input has a determining list of at
most wR byte observations, where R counts charged read transfers and
w is their capacity in bytes (32 on Zen 2, 16 on Neoverse). This
relaxation grants arbitrary computation, extra state and even unrelated
byte addresses within a transfer. It includes every terminating execution
of a correct deterministic adaptive probe machine: each step finishes or
requests a list of w-byte probes, pays for each and continues using the
answers. Replaying on agreeing inputs gives the same observations and
output. Short transfers may duplicate keys.

Separately, if untouched output positions retain their initial values,
every changed position must lie in a charged write. This gives a worst-case
write floor: on zero input with the output initially all ones, all 4,096
positions must change. This is not a per-input store floor. Zen 2 and
V3 hot-v1 need only the read floor. The calibrated Neoverse clocks
require both obligations on the same hard execution.

For ordinary x86-64 and AArch64 execution the required refinement is that agreement on
the input bytes read reproduces the result, and those bytes fit in the
charged transfers. Where a write floor is used, charged writes must
also cover the changed bytes on the hard input. Equal state and read values give equal subsequent
addresses and state; reads of earlier writes reveal no fresh input. This
argument and the correspondence of the witness slice to hardware are
external assumptions, not a verified full-ISA semantics.

### Least traffic

For the AArch64 256-byte unroll, count explicit accesses in the region.
Log each read sector as its input page number (1–4) and zero-based
16-byte offset in sectors. Log each output sector by offset. Count both
halves of a Q pair separately. The witness has only full paired accesses.
On every legal entry it reads each input sector exactly once and writes
each output sector exactly once; it does not read the old output.

Use the same worst-case competitor relaxation as the calibrated
Neoverse clocks. The witness attains the componentwise least pair
(R,W) = (1024,256). Thus it is optimal for **every** function of these
counts nondecreasing in both arguments, even with ties or nonlinear
interactions. A richer cost inherits the bound when it dominates that
function on every eligible trace. That bound certifies optimality
when the witness also attains it. Traffic here excludes speculative and
cache-line traffic, code fetch, call machinery and microarchitectural
work not in the architectural operands.

### Per-call traffic

Allow the program to observe the old output as well as inputs.
Append the old output at byte keys 16384 through 20479. A deterministic
adaptive reader returns a patch: keep the original byte or assign a value.
Given the same answers it returns the same patch. Charge all input and
old-output observations to R; charge at least the assigned positions
to W. These are architectural data transfers of at most w bytes each.
The patch need not be materialized. A concrete machine can supply the
last assigned value at each position it wrote.

Every input byte is observed, by sensitivity. For each output byte, vary
only its old value. A reader skipping that observation returns the same
patch on both runs. Keeping that byte would give two different outputs
where the specification requires one. Thus each output byte must be
observed or assigned. On **each** call,

    w R ≥ 16384,   w (R + W) ≥ 20480,   w W ≥ number of changed bytes.

At w = 16 the witness minimizes R and R + W simultaneously. This covers
every monotone tariff on those two counts, including nonnegative linear
prices with reads at least as expensive as writes. It does not give the
worst-case store count on an already-correct destination. For d changed
bytes the final shared row alone gives a per-call floor of

    ceil((3 × 1280 + 2 × ceil(d/16)) / (2c)).

With no changed bytes this is 384 cycles on V3 or 480 on V2. With all
bytes changed it is 436 or 544. These are statements about the model.

To test sharpness, allow adaptive rounds of independent transfers.
Within a round charge its trace, and give the reader the ordered answers
to its probes. Between rounds computation is free. One strategy reads all
five pages, stops if the fifth is correct and otherwise writes the entire
answer. Check its correctness on arbitrary inputs and the price of its
read-only path. This strategy uses the observation relaxation, not the
instruction decoder. It is not an AArch64 implementation.

## x86-64 events

The Zen 2 models operate on a finite sequence of events in execution order.
Each repeated operation contributes one event per iteration. Expand
scattered and implicit memory accesses. For each operand count every
naturally aligned 32-byte sector touched, separately for reads R and
writes W. Charge both directions of read-modify-write and count repeated
accesses again. I counts write transfers using an index register, S the
unindexed write transfers without a vector operand. One transfer cannot
reveal more than 32 input bytes.

Each event carries encoded length, class, register address sources, data
sources, destinations, last store to each byte read (deduplicated),
vector participation, comparison marker and static branch site. Use the
following conventions for the page instruction families:

- Count control transfers as branches. Plain register or memory transfers
  (including MOVZX) are moves. Other operations with a vector register
  are vector operations; the rest are integer operations. Count once
  per event, even with a memory operand. LEA is integer with data sources.
- Track true dependencies on architectural registers and flags. A GPR
  write below 32 bits and a legacy SSE write also read the old enclosing
  register; 32-bit GPR and VEX vector writes need no such merge. Same-source
  XOR or SUB zero idioms do not read the cancelled source. Entry values
  are ready at zero. An invariant base can be omitted. Each destination
  becomes ready at completion; stores supply writer dependencies to loads.
- Mark CMP and TEST as comparisons. Identify branches by instruction
  address within a region. No branch prediction state carries across calls.

All divisions in pressure terms round up. Span is the greatest completion
time, initially zero. Missing history contributes zero. The models price
every event sequence; prediction outside the measured families is untested.

## Reusable clock primitives

A resource charges nonnegative integral units per event and serves a
positive number of units per cycle. Scale both counts to represent rational
rates. Its pressure is the ceiling of total units divided by service rate.
Independent bottlenecks combine by maximum. An additional nonnegative
penalty may be paid after overlap.

A packing rule limits total events and the subset consuming a restricted
slot in a group. An eligible adjacent pair can share one slot. Each group
after the first advances the earliest release by one cycle.

Admission gates can act at release or at execution start. Each selects
events by a target-defined predicate. An ordered gate with depth k
waits for the kth previous insertion's prefix completion time. Weights
add copies of that time **after** admission. A pooled gate waits for
the kth largest individual completion time of selected events. Start with
empty histories and use zero until enough events have arrived.

Release cannot precede the prior release, group start or release gates.
Address computation waits for release and address sources. A load waits
for its address plus the load delay and each supplying store's availability
plus the forwarding delay. Execution waits for those results, the data
sources and the start gates. Completion adds execution time. Each defined
value becomes available after its own result lag. Only completion enters
the gate histories and span. The admission predicates, capacities, fusion
pairs, delays and control penalty are parameters of a target.

## x86_64/zen2/hot-v1

The original clock (Flint 1). For N instructions, B encoded bytes, A
integer operations, V vector operations and J branches, price is

    max((R+I)/2, W, (R+W)/3, N/6, B/32, A/4, V/4, J, span).

Release instruction j (zero based) at the later of floor(j/6) and the
completion of everything through j−192. Wait for address operands and
last writers, then add five cycles for a read. Wait also for data sources.
A move from memory without a store completes then; everything else takes
one more cycle. Prediction is perfect.

## x86_64/zen2/hot-v2

Price is

    max((2(R+I)+S)/4, W, 10A/33, rename groups, span) + 21E.

E counts static branch sites executed more than 64 times, once per
such site. This models a long loop exit. Greedily pack consecutive
operations into groups of at most five, at most four touching a vector
register (moves included). A branch immediately after a comparison
shares its slot. The first group starts at cycle zero.

For each instruction, take the latest of:

1. The previous release and this rename group's start cycle (group index).
2. Completion of everything through the 224th previous instruction.
3. For a read, completion of everything through the 44th previous reading
   instruction; for a write, likewise the 48th previous writing instruction.
4. For a vector execution, the 100th largest previous vector execution
   completion time. Vector executions include vector stores and exclude
   other vector moves. Count ties with multiplicity.

This is release. The pointer waits for release and address sources.
A read waits until five cycles after pointer readiness and until eight
cycles after each supplying store completes (six for a scalar read).
Start waits also for all data sources and, for vector executions, the
20th largest previous vector execution completion time. A non-storing
move completes at start, except a scalar load merging with its old
destination. All other operations take one cycle from start.

## x86_64/zen2/hot-v3

Price the trace twice. Keep the greater of hot-v2 and the following
variant. Change only the read history: after a reading instruction that
also writes memory, append its prefix completion time **three times**
instead of once. A read still waits for the 44th previous insertion before
making its own insertions. The weight is empirical. It models queue
pressure without extending forwarding latency on a serial chain.

Taking the maximum preserves every hot-v2 lower bound. A trace without
read-modify-write instructions has exactly its hot-v2 price.

## x86_64/zen2/hot-v4

Take the maximum of hot-v3 and a second constraint. Run the weighted
history variant of hot-v3 with two changes:

- Definitions produced by a read-modify-write become available to
  dependent operations one cycle after its completion. Keep its own
  completion time for retirement, history insertion and span.
- Let K count branch sites visited at least twice. Replace E by
  max(E, K−1), allowing at most one short loop to exit without a penalty.

## Distinguishability

A predictor restricted to features F must give identical predictions at
identical F. For measured costs a ≤ b in common units and a factor p/q
with p ≥ q > 0, any single prediction within tolerance of both requires
q² b ≤ p² a. A strict violation rules out the entire feature family on
that pair of samples. This tests the supplied observations, not all
future measurement noise or the physical cause of a difference. For a
finite sample the pair test is also sufficient for rational predictions:
assign each feature class q/p times its largest observation. This is an
in-sample feasibility test, not a generalization guarantee.

## Zen 2 validation

Target: maximum max(prediction/median, median/prediction) ≤ 1.2 on
held-out page implementations. The measurement is steady-state user core
cycles on a Ryzen 9 3900XT, one thread, warm TLB and code, five contiguous
pages hot in L1, temporal operations. Repeat a stripe for measurement;
the algorithm must still handle fresh contents. The call harness includes
cleanup and return. Compare v1 as originally published (body alone); v2
through v4 add four cycles for this harness only. Neither certificate prices it.

Keep the original nine measurements and the expanded 65-case audit.
The v1 audit comprises the 56 additions. For v2, 51 cases were used
in fitting; 13 later cases share generators with the fit. Report the
clean-entry legacy SSE control separately from dirty-entry SSE: they
have identical bodies but different entry state.

Test the frozen clocks on eight additional schedules: indexed with a
tail, descending traversal, staged input loads, interleaved page halves,
mixed vector widths, scalar/vector mixing, software pipelining and scalar
read-modify-write accumulation. Score these separately. Include every
schedule in the maximum. Fit the v3 queue weight on those results and
15 further variations of accumulation through memory, keeping the older
controls. Validate v3 separately on eight previously unmeasured schedules
varying width, grouping, order and distance between updates. Use that
run to calibrate v4, then hold out eight more schedules, including several
loops in one region.

Do not infer an error
bound for arbitrary programs, page placements, callers or cache levels
from these cohorts. The 1.2 target is an empirical gate, not a theorem.

## aarch64/neoverse-v3/hot-v1

One event per executed A64 instruction, including setup, the final
conditional branch and every repeated instruction. Count aligned 16-byte
sectors touched by each memory operand separately for reads R and writes
W, expanding implicit and scattered accesses. Charge both directions for
a read-modify-write. A contiguous register pair is one memory operand.
Repeated accesses pay again. No transfer can reveal more than 16 bytes.

An event occupies four encoded bytes. Control transfers are branches,
plain register and memory transfers are moves, SIMD arithmetic is vector,
the rest integer (including MOVZ). Track true dependencies on X, V and
flags, with address inputs separate from data. A partial write preserving
bits also consumes the old value. Loads depend on the last writers of
the bytes read. Entry values are ready at zero. SUBS writes NZCV; B.NE
reads it. Single and paired Q transfers use the whole register(s);
D loads and .8B results clear the upper half. In the supported loops
no store feeds a load. Control flow is priced on the executed path.

Use the reusable clock primitives. Pack up to ten instructions per
group, at most four integer or branch instructions together. No fusion,
queue gates, availability lag or exit penalty. Load and forwarding
delays are six cycles. Pure loads need no additional execution;
vector arithmetic and vector stores take two cycles, everything else
one. Take the maximum of groups, span and these rounded pressures:

| Demand | Per cycle |
|---|---:|
| R | 3 |
| W | 2 |
| R + W | 4 |
| Vector arithmetic + vector write transfers | 4 |
| Branches | 3 |
| Sum over instructions of max(1, reads + writes) | 10 |

Rates and latencies are estimates based on the
[Neoverse V3 optimization guide](https://developer.arm.com/documentation/110079/0002)
(sections 2–4). Instruction grouping and transfer-weighted dispatch are
approximations, not an exact macro-op decomposition. All event sequences
have a price. The read capacity is a law of this clock.

## Neoverse V3 validation

Target AWS Graviton5, one pinned vCPU, warmed code and TLB, the same five
contiguous L1-resident pages. Score the witness and all frozen control
loops: pair and single transfers, different unroll factors, XOR trees,
staged loads, narrow vectors, pointer pressure and a carried dependency.
No fitting to this cohort. Compare the body prediction directly to
median user core cycles per call including the loop and call wrapper;
do not subtract overhead. The goal is a worst symmetric factor ≤ 1.2,
separately on each launch. Report elapsed time separately. Without an
unmultiplexed CPU cycles event the accuracy gate is unscored. Neither
timer ticks nor nominal frequency substitute for counted cycles.

## AArch64 transfer experiment

Fix the same instruction and calling boundary on two independent targets:
AWS Graviton5 (Neoverse V3, c9g.medium) and Graviton4 (Neoverse V2,
c8g.medium). Each launch uses one guest vCPU on Nitro. The observation
is user-mode CPU cycles, not exclusive ownership of a metal server.

Keep the original eleven V3 predictions and first measurement intact.
The expanded fit cohort varies loop size, read and write redundancy,
integer and vector work and recurrence length. These are calibration
data. A second calibration cohort varies store bursts and address order,
pairing on one side only, pointer splitting and short carried chains.
Reserve different schedules for validation: lane-width mixtures,
reordered page segments and multi-chain dataflow. Freeze prices and
linked function digests before collecting those measurements. Score
all cases separately per launch using the same symmetric factor and
1.2 threshold. Do not exclude outliers by timing.

For controls, accept a decoded loop only when its expanded path has
in-bounds accesses, the required alignments, disjoint input and output
roles, legal destinations and valid counter and pointer updates. Reject
other paths instead of silently pricing them without forwarding or splits.
This check limits measurement tooling, not the competitors of a proof.

Keep the same rounds, warmup and trip counts. For new cohorts, group
user instructions with user cycles. Count the body plus the five pointer
moves, indirect call, return, counter decrement and branch per call.
A successful sample must have an unmultiplexed counter group; its
retired-instruction count must agree with the decoded path plus those
nine instructions to within one percent. Record the raw counts, time,
MIDR, kernel and instance type. Identify each cohort by its sources,
flags and ordered list of cases. Bind the executable separately to the
actual linked functions; include the return in each function digest.

## Shared service and worst-case traffic

For a stream of events, let R and W count two kinds of work. A shared
resource spends a credits on each first-kind unit and b on each
second-kind unit and supplies s > 0 credits per cycle. Charge
⌈(aR + bW)/s⌉, rounding **after** combining the work. A trace needing
at least r and w units therefore costs at least ⌈(ar + bw)/s⌉.
The individual lower bounds must apply to the *same* trace.

For the calibrated AArch64 models use a worst-case trace:
A through D are zero and every old output byte is 255. Allow arbitrary
computation. Require an accounting of the determining reads and a
frame for the output (each byte outside the charged writes retains its
entry value). Even at this input changing a single input byte changes
the answer. Thus R ≥ 1024 and W ≥ 256 at 16 bytes per transfer. A
competitor may use fewer writes on an easier input. Its worst case
includes the hard one. The model need not predict a physical minimum.

A reuse history records one key per write transfer, in operand order
and increasing address order within an operand. A key is charged again
for contention if it occurs among the last d insertions, including
multiplicity, before its own insertion. Start with an empty history.
Use the aligned sector address as the key. Every additional charge is
nonnegative; the traffic lower bound is independent of the history.

## aarch64/neoverse-v3/hot-v2 and aarch64/neoverse-v2/hot-v1

Use the V3 v1 instruction facts, packet rule and latencies on both
targets. The extra history sees output sector numbers; a D store to
either half names the same 16-byte sector. Use d = 4. Let H count reuse
hits, V vector arithmetic, T vector write transfers, J branches, and
M the sum of max(1, reads + writes) over instructions.

Set c = 5 on V3 and c = 4 on V2. The parameter scales the three
sustained service rates together. It is not the number of physical ports.
Compute P as the largest of these individually rounded-up pressures:

    5(R+W)/(3c)      shared memory service
    4M/(5c)          transfer-weighted dispatch
    5(V+2T)/(4c)     vector execution and store data
    J/3              branch service
    3(W+H)/4         repeated-sector store pressure

S is the packet-constrained span. D is the dependency depth with all
instructions released at time zero and the same operation delays. Price:

    max(P, S, groups, D, ceil(2(P+D)/3)).

The last term allows at most 1½ units of combined progress per cycle on
two timelines of lengths P and D, each individually limited to one. Use
D rather than S so packet release is not also counted as dependent work.
This overlap rule is an empirical hypothesis. The rates, overlap and
reuse distance are fitted to the calibration cohorts, not documented
limits of the physical cores. Apply the formula to all finite traces
without consulting function identity, loop unroll, page size or answer.

### First holdout

In `blind.h`, `rebuild` and `rebuild256` are previously seen anchors,
not new tests. Score the other fourteen independently per launch:
backward offsets, a zipper tree, interleaved halves and columns, mixed
D/Q widths, a cross-lane dependency, two and four recurrent chains,
three- and five-sector write stripes, intermediate parity stores, and
a shifted fetch phase. The latter reuses `pair128`'s bytes. Also report the maximum including both anchors.
All of these are legal page implementations. None relies on results
of a prior call. Use two independent launches per target with the same
binary; the gate must pass on each launch, not a pooled median.

### Address experiment

The first holdout is now evidence against the frozen clocks. Keep its
predictions and measurements. Before fitting a successor, compare
eight Q outputs per iteration with one to eight streams and different
low address bits. Keep the executed register graph, instruction counts
and alignment fixed. Separately rotate a fixed number of extra single
stores through one to eight sectors and contrast paired transfers.
The output is still the exact RAID-5 answer. These are diagnostic cases,
not an independent validation of any successor.

In `phase.h` rotate the low sector within each line independently
of traversal order. Compare sequential traversal to cycling through
eight lines, with and without staggering the sector. Repeat at both
64- and 512-byte spacing. Separately increase load pressure while
holding one or two recurrent XOR chains fixed. In particular, test
whether the combined-progress term predicts a slowdown near the
crossover between traffic and depth.

## aarch64/neoverse-v3/hot-v3 and aarch64/neoverse-v2/hot-v2

Keep the dispatch, vector execution, branch, packet, latency and
hard-input rules. Weight read and write transfers separately, replace
the store row, add a vector issue row and allow 5/3 rather than 3/2
units of combined progress:

    shared: (3R + 5W)/(2c)

    store:  (8W + 3((H₄ − H₁) + (H₆ − H₁)))/10
    issue:  5N/(4c) + A/12
    price:  max(P, S, groups, D, ceil(3(P+D)/5))

Round each entire row up once. N counts instructions with a vector
operand, including moves and memory operations. Hᵢ counts hits in the
last i output transfers. An immediate rewrite pays only the base cost;
other reuses at distances 2–4 pay twice the surcharge of distances 5–6.

Keep a second history of (input stream, 16-byte sector offset from that
stream's page base), one key per read transfer, in address order within
a load. A counts transfers for which **any** of the previous four reads
was in the same stream at a different offset congruent modulo 32 sectors.
Both histories start empty. These are periodicity and distance features,
not claims about physical banks or queue sizes. The measured address
envelope uses five consecutive pages in input order followed by output.

The eligibility relaxation need not constrain either auxiliary history:
even granting a competitor free choice of both, the mandatory joint
traffic row still applies.

### Second holdout

Freeze `reserve.h` and its predictions before measuring. Score the two
witnesses as anchors, the remaining hand schedules as new tests and
Clang's loops as an external comparison. Require every case to pass on
each of two launches per core. Do not pool launches or retune the clock.

The compiler cases have the same page contract but use the wider AAPCS64
scratch set (X8–X13) and, for the two CPU-specific builds, SVE2. They
are controls, not certified regions. For these loops charge setup ADDs,
MOV, NOPs and SUBS as integer operations (NOP has no dependencies),
and a destructive three-input EOR as one vector operation. A post-index
pair emits a memory operation followed by an independent integer update
of the same base, both reading its old value. Count one retired instruction
for that pair. Count setup, padding on the executed path, and all loop
trips; omit the final return as for the witnesses. Check the byte countdown,
back edge, alignment, stream roles and per-iteration pointer increments.

### Width and recurrence diagnostics

`pulse.h` separates the effects of narrow transfers, unrolling and
loop-carried data. Vary loop size with contiguous D and Q moves. Vary
the branch period without changing total carried work, then break a
recurrence or take the store off its critical path. These are calibration
rows for explaining misses in `reserve.h`.

## aarch64/neoverse-v3/hot-v4 and aarch64/neoverse-v2/hot-v3

Use the locality clocks with a different vector issue row. A single
scale for both 64- and 128-bit forms overcharges D-width work. In the
width and recurrence diagnostics the same chain was slower on one
lane of a paired store than off the store path. Test two hypotheses:

* Count a D-width vector operation as four issue credits rather than
  five. Let F count the 8-byte forms among N (loads, stores and EOR).
* At a multi-source store, read the last-ready time of each data
  register on the packet timeline, with entry values ready at zero.
  Floor each time at the store's release. If the latest exceeds the
  earliest by more than two load latencies (12 cycles), charge one
  extra store execution delay (2).
  Let B sum these delays. Use pre-store times; do not add B to depth.

    issue: ceil((5N − F)/(4c) + A/12) + B

Use natural subtraction. The 12-cycle tolerance separates short
feed-forward differences from sustained imbalance; it is fitted, not a
measured queue size. No trace is exempted from the accuracy test. Free
choice of F and both histories still cannot escape the shared row.

### Final holdout

Use `trial.h` on two launches per target. Include the two witness
anchors. Score the distinct GCC 16.2 schedules for `compiler.c` with
and without unrolling separately from the new hand schedules. The latter
test paired versus split stores, changes of operand order, balanced and
asymmetric recurrences, mixed widths and staggered addressing. Keep every
case. Apply the same per-launch threshold to all three groups.

GCC's indexed loops use the AAPCS64 scratch set. A register-offset
access depends on both address registers; charge one aligned Q transfer.
Check the zero initial index, derived indices, stride, compare to
4096 and branch target. MOV, ADD, CMP and executed padding each take
one integer operation. CMP sets the flags for B.NE. The control
adapters model the executed path, not the full ISA.

## Comparing work and time

A work profile assigns a nonnegative count to each named coordinate.
A uses no more than B if every count is at most B's. This is equivalent
to ordering A before B under every nondecreasing tariff. Include the
input in the coordinate for a pointwise comparison. Separate worst
cases can hide a reversal on a particular input. A least profile attains
all coordinate minima on the same witness. A Pareto-efficient profile
merely lacks a competitor that improves a coordinate without worsening
any. For a finite list, keep all such undominated contenders (the
frontier), including exact ties. Every discarded contender has a
replacement on the frontier that uses no more.

A comparison fixes the target, workload, measurement boundary and
statistic. Let T be the observed time for equal work in common units.
An order is a reflexive, transitive relation on contenders. A score
respects an order if a required comparison a ≼ b implies score(a) ≤
score(b). With p/q ≥ 1, a ranking is acceptable when

    score(a) ≤ score(b)  implies  q T(a) ≤ p T(b).

Ties require both directions. For a finite cohort such a score exists
exactly when q T(a) ≤ p T(b) on all required comparisons. Otherwise
each violating pair is an obligation for a refinement: at least one
additional coordinate must cost strictly more on a than on b. The
criterion concerns the supplied observations, not future executions.

For archive diagnostics compare medians of equal-size batches within
each launch only. Report the worst forced ratio, with one as the
minimum. Test ties within the cheapest predicted class, any choice
from that class against all contenders, and any choice from its
undominated frontier against all contenders. Repeat the choice and
frontier comparisons after minimizing dynamic instruction count among
the cheapest. Keep all residual ties. These selections range over the
observed controls, not the certificate's competitor class. Also test
the full predicted order, reads and writes, and a diagnostic profile
used to compute the frontier. Use the latest replayed clocks. Omit the
clean-entry Zen 2 diagnostic and separate V3 pilot.

A tariff exposes a fixed vector of counts and a price nondecreasing
in those counts. Combining two tariffs by any nondecreasing binary
operation concatenates their vectors. Scaling a price or converting
demand to whole cycles retains the underlying count. A profile may
add coordinates without changing its price.

The archive profiles include reads, writes, instruction count and
the following tariff inputs, before rounding and maxima:

* Zen 2: each component pipeline's resource demands, packet count,
  span and exit penalty.
* Neoverse: span, packet count, resource demands, writes, both
  non-immediate reuse counts (H₄ − H₁ and H₆ − H₁), width-adjusted
  vector work (5N − F), address conflicts, store imbalance and depth.

Componentwise comparison must imply the corresponding price comparison
on every trace. It need not imply a time comparison. Both Neoverse
cores use the same work vector with different rates.

A floor on model price is a floor on elapsed time only with a separate
one-sided comparison to that time. Model accuracy within a factor e
on every competitor bounds the loss of choosing a model minimum by
e² for the same objective. Neither a finite validation set nor the
duration of an incomplete implementation establishes a capacity law.

To transfer a certified lower bound L in units of work, show that every
correct competitor has an eligible execution whose work is at most
r times its elapsed time, with r positive. If the witness takes time T
and q r T ≤ p L, it takes at most p/q times any competitor's time.
Use one objective throughout, including the caller and input policy.

## Combining independent outputs

Singleton tokens naming one output group are free, including repeated
sources. With fan-in bound d, an event may pool up to d blocks
of tokens into one, retaining multiplicity. The entire resulting block
is available to all later users, including users of earlier values.
Distinct groups may share a block. To satisfy a group requiring n
raw operands, some block must contain at least n tokens of its label.

In this relaxation the exact event budget is the sum over distinct
groups of max(0, n − 1) at fan-in two or floor(n/2) at fan-in three.
Each expression is superadditive in n, vanishes on singletons and
increases by at most one per permitted merge.

A fixed acyclic circuit has free source wires for observations and
one result per gate. A gate computes any deterministic function of
at most d earlier wires. All wires remain reusable. If each required
output appears on a wire, count any disjoint sets of essential source
keys for those outputs. Essentiality may be witnessed on a different
input for each key because the wiring is fixed. Every such circuit
admits a pool plan within its gate count.

To apply this to instructions, justify the circuit projection, including
implicit dataflow, and the number of gates charged per instruction.
An adaptive execution need not be a fixed circuit. Token coverage by
itself establishes neither functional correctness nor execution time.
