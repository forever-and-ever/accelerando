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
w is their capacity in bytes (32 on Zen 2, 16 on Neoverse V3). This
relaxation grants arbitrary computation, extra state and even unrelated
byte addresses within a transfer. It includes every terminating execution
of a correct deterministic adaptive probe machine: each step finishes or
requests a list of w-byte probes, pays for each and continues using the
answers. Replaying on agreeing inputs gives the same observations and
output. Short transfers may duplicate keys.

Separately, if untouched output positions retain their initial values,
every changed position must lie in a charged write. This gives a worst-case
write floor: on zero input with the output initially all ones, all 4,096
positions must change. It does not give a per-input store floor. Only the
read floor is needed for optimality.

For ordinary x86-64 and AArch64 execution the required refinement is that agreement on
the input bytes read reproduces the result, and those bytes fit in the
charged transfers. Equal state and read values give equal subsequent
addresses and state; reads of earlier writes reveal no fresh input. This
argument and the correspondence of the witness slice to hardware are
external assumptions, not a verified full-ISA semantics.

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
