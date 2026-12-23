# AV1 compound prediction · prep64

Specialize the 8-bit dav1d 1.5.3 unscaled motion-compensation
temporary callback to 64×64 pixels with zero horizontal and vertical
phase. This includes the integer branch of both bilinear and regular
eight-tap prediction. It does not include motion interpolation,
edge extension, the second reference or averaging.

| Entry | Rule | Reason |
|---|---|---|
| Linux little-endian AAPCS64 | X0 = destination d, X1 = source p, X2 = positive byte stride s ≥ 64, W3 = W4 = 64, W5 = W6 = 0. SP aligned to 16, NEP clear, ordinary memory, Advanced SIMD enabled. | Match the dispatched callback, including all seven arguments. |
| Footprint | Read only 64 bytes starting at p + y·s for y = 0…63. Write only the disjoint 8192 bytes at d, aligned to 64. The source rectangle, including row gaps, and destination do not overlap and their exclusive ends are below 2⁶⁴. | The decoder can start at an interior pixel and uses pitched frames. It owes no readable row padding. |
| Exit | Return normally with the standard preserved state. In little-endian halfword 64y + x of the temporary store 16 times the unsigned source byte at p + y·s + x for 0 ≤ x,y < 64. All other public memory unchanged. | Four fractional bits, zero bias. All byte values permitted, including boundaries. |

Use the Neoverse V3 **cast-v1** joint clock for the aligned hot
case. Lower a Q load pair to two wide loads and a Q store pair to
two vector stores, in register order. Each unsigned widening shift
is one two-tick vector operation. Include counter initialization,
address increments, flags, branches and return. As in cast-v1 the
two halves of a pair may be scheduled separately. Include all
register producer edges and ordered dispatch. Require a joint
schedule, not separate capacity and latency tests.

The body advances by s after each row, including a dead final
addition modulo 2⁶⁴. A lap covers 1, 2, 4 or 8 rows. A variant
can replace a store pair by two STR Q instructions to the same
two addresses in order, adjusting the backward branch. Each
becomes the same two priced stores; instruction counts differ.
NEP and register observations follow the base AAPCS64 model.
The code is immutable and executable; the entry point does not
require a BTI landing pad. Normal memory accesses are
permitted throughout the stated buffers; faults and concurrent
modification by the environment are out of scope.

Minimize worst-case sustained ticks per independent call: all n
calls ready at zero, distinct logical inputs and output obligations,
each call's return observable. Charge through completion with
bounded fill and drain once per batch. There is no blocking caller
dependence in this objective. Every changed output byte must be
covered by a paid write transfer of its aligned 16-byte sector,
including effects of combined, bulk or implicit writes. Admission
of other instructions to this accounting is a projection assumption.
Rivals can use arbitrary algorithms, access order and temporary
state. Correctness applies even outside the timing sample.
The lower bound also grants rivals reads of the old destination,
arbitrary private storage and arbitrary choice of plan at each
call. In a second relaxation each write payment can cover any
16 byte positions. Filling the old destination with FF forces
every byte to change, for every source. This is a worst-case
construction, not the input stream used for hardware measurement.

For sorted arrivals, start the next call at the later of its
release and the preceding start plus 256. Compare completion of
the entire prefix. Overlap calls only as independent jobs; the
clock does not infer independence for a caller that reuses the
same mutable block.

The physical test is separate. In the primary hot window, every
eighth output sample starting with the first must change its low
byte to a nonzero value between successive calls. Use the same
destination, count logical changes even across combined stores,
and waive the first call, high bytes and zero answers. The
proposed allowance is 52/25 arbitrarily placed contiguous 16-byte
patches per gross user cycle plus 256 per 131072-call window. It
is not a law of the processor. A reference averaging at most 270
cycles leaves no >1.10× cycle win under this hypothesis. Other
inputs, layouts, wall times and the dispatch adapter require
separate evidence.

## Neoverse V3 · kiln-v1

A refinement after the cast-v1 miss. Keep the cast-v1 jobs, capacities,
dependencies and deadlines. Also pay at execution issue from a shared
budget. No fee at dispatch. Use nonnegative integer prices a (read),
b (new payload), c (write), e (unpaired premium), with b ≤ c and
c positive.

* Charge a per normalized read, c per sector written and e extra per
  unpaired write. STP Q is paired; STR Q is not. For the rival lower
  bound even the paired rate on every transfer is allowed.
* Each normalized vector arithmetic operation pays b. All operations,
  including loads, gathers and in-store assembly, must pay b per
  additional payload needed to meet the inventory rule below. A plain
  load need not pay twice. There is no fixed limit on extra payments.
* Rivals may use a private stack, code, tables and arbitrary private
  state independent of the input. These lie outside public data. They
  do not confer free payloads. Public bytes outside the source pixels
  and old destination are arbitrary, even on the hostile input.

The projection has two obligations on the same returning path:

1. The observations determine the output. Changing unobserved source
   bytes while keeping the observed bytes fixed cannot change the
   required output. Each charged read covers at most 16 source bytes.
2. An untouched sector keeps its initial value. A sector touched just
   once with all bytes changed requires its final payload in stock or
   in the list of paid results. A result can be reused without limit.
   Stock grants all incoming vector registers and even any block
   containing a byte equal to 00, FF or any source or old destination
   byte. A partial writer can pay for multiple touches instead.

The witness is charged on every legal call. For exclusion it suffices
to project returning paths on one adversarial input: FF throughout
the old destination; in each eight-pixel group use 0x11 plus the low,
middle and high octal digits of the group index, repeating the high
digit for the remaining pixels. The caller supplies zeroed vectors.
No claim is made that every A64 instruction passes this projection.

Set P = a + 2(b+c). For refill r between 1 and P, at most
r×(v−u) + P−1 points may issue in **every** half-open tick interval
[u,v), across all calls. Charge the same burst once per interval,
never per call. No sharing payloads, observations or hidden state
between calls. Nominal (a,b,c,e) = (1,2,2,1), r = 8. These are model
parameters, not a silicon bandwidth guarantee. A surcharge gives a
floor for split forms; a floor alone is not a schedule.

# Replacement contracts

A boundary fixes the legal entry states, the permitted effects during
execution and the observations owed on exit. A region ends at a specified
continuation, often with extra live registers. A function ends on return
to an arbitrary conforming caller. Neither boundary implies the other.

An execution adapter must account for all paths; an arbitrary relation
is not evidence of completeness. A behavior reports all possible finite returns (final state and trace)
and whether **any** maximal execution fails. Failure includes an unsafe
prefix, a fault, getting stuck or diverging. From every legal entry there
must be a return, no possible failure and a valid postcondition on
**every** return. A successful run cannot excuse a losing alternative.
A deterministic partial execution graph suffices only when it describes
the entire behavior: absence means failure. Sequential execution propagates
failure, including a missing continuation after any intermediate result.
Join the traces before pricing them; costs need not add.

The observer may distinguish results, preserved state and the continuation.
Two exits are interchangeable when their observations agree. Two programs
agree for a caller when both always return safely on legal entries and
every pair of exits from the same entry gives that caller the same
observation. A relational contract need not determine every observation. Restoration
is judged at exit. Access rights, platform invariants and safety hold
throughout, including inside helpers. Projections must preserve these
obligations; omitting a field from a projection does not waive it.

A machine with private control state may interleave data reads and
writes. The next action depends only on that state and prior replies.
Read the current contents, including writes to scratch or output.
Apply writes in program order, last writer wins. Count each access
against its event. If two initial stores agree on the addresses read
before their first overwrite, the same execution is possible with the
same replies and final patch. Untouched locations retain their initial
values. This is a simulation obligation, not a ban on spilling.

The interface between such a machine and a caller supplies the initial
private state and memory, reads out final registers and memory and
projects the ordered event trace. On an input family, the private
state must start fixed. Each initial cell depends on at most one
observation. Reading back the same patch and final private state must
give the same projected answer. No global read count is assumed.

## Worst-case certificates

A witness implements the contract. **Every** legal run costs at most U.
For each admitted correct competitor, **some** legal run costs at least L.
The witness itself must be admitted. L = U proves worst-case optimality
without assuming a single path, a finite input domain or a maximum for
other programs. A lower bound on one path and an upper bound on another
path of the same program do not suffice.

To replace the witness in such a certificate, preserve totality and
match each new return to an old return on the same entry with the same
priced trace and the same caller observations. The new code must still
be admitted. For a replay condition on a uniquely specified answer,
a matching old trace supplies the same observation budget.

A hard family varies part of an entry while holding its context fixed.
Every member must be legal. Project a uniquely specified answer from a
returned state.
On a hard run, record observations covered by its budget. Changing the
entry within the family while preserving those observations must allow
a run with the same projected result. Correctness then makes the
observations determining. For joint bounds charge all demands to that
same execution. A machine may have other, cheaper paths. The competitor class includes
all behaviors satisfying the stated replay and change-accounting laws,
even those not presented as machines. Per-access charges imply these laws;
the converse need not supply any operational explanation.

If a list of distinct keys both determines the answer at the hard
input and consists entirely of essential keys there, it is a least
determining set. Independent problems on disjoint key spaces with
both answers observable have the disjoint union of their least sets
at the paired input. This does not add costs or independent worst
cases. A hidden copy of either answer would invalidate the replay law.

## Ordinary functions

These rules apply to callable symbols, including all transitive work.
The caller supplies ordinary write-back memory. Input buffers are data,
never fetched as code.

### Common rules

| Rule | Obligation | Reason |
|---|---|---|
| Freedom | Any legal user instruction, enabled extension, control flow or temporary register contents consistent with the platform. Restore what the caller owns on return. | Admit ordinary compiled code, including non-leaves. |
| Effects | Use the declared buffers as data, private stack, read-only constants and helpers. Respect permissions throughout. Return normally with ordinary memory ordering. No other visible effects. | A caller supplies no additional buffers or mutable workspace. |
| Stack | Declare a finite bound including callees. Give both implementations the larger extent, disjoint from code and buffers. | Allow spills without a leaf-only rule or fixed stack cap. |
| Isolation | One thread, independent calls. No input advice, cross-call reuse, timing observations, nonarchitectural channels or external work. | Compare one answer on fresh data, not a cache or a batch. |
| Boundary | Independently callable, unknown callers. Include helpers and cleanup. Exclude incoming call, caller setup and external dispatch. No inlining. | Keep the same replacement interface. |
| Assumption | ELF extraction, ABI and address mapping must be faithful. Agreement on charged input observations must permit replay of the same result. | Apply the proof beyond the checked instruction slice. |

### AAPCS64

| Rule | Obligation | Reason |
|---|---|---|
| Platform | Linux AArch64, little-endian, Advanced SIMD. All enabled extensions, including SVE2 where available. Base PCS, non-streaming, private ZA. No X18 reservation or enforced landing pad. | Ordinary Linux C calls without scalable arguments, results or branch protection. |
| Return | Resume the entry link. Keep SP aligned at public interfaces and stack accesses. Restore SP, X19–X29, low 64 bits of V8–V15 and required FPCR state. No red zone. | X0–X17, LR, other vector bits, predicates, FFR, NZCV and FPSR are volatile. X18 is platform-specific. |

### System V AMD64

| Rule | Obligation | Reason |
|---|---|---|
| Platform | Linux x86-64, AVX2 enabled, no CET. RSP + 8 is 16-byte aligned. | No register is promised to carry the return address. |
| Return | Resume at the return address in the entry stack slot with RSP advanced by 8. Restore RBX, RBP, R12–R15, x87 and MXCSR controls. Clear DF and return in x87 mode. | All YMM registers are caller-saved. A 128-byte red zone is available subject to call rules. |

The platform obligations include the applicable
[AAPCS64](https://github.com/ARM-software/abi-aa/blob/2026Q3/aapcs64/aapcs64.rst)
or [AMD64 psABI](https://gitlab.com/x86-psABIs/x86-64-ABI) rules, including
valid control state at public interfaces. Each candidate must bound
its private stack use, including nested calls.
Compare on callers providing at least the larger declared extent,
disjoint from the data and code. The projected stack has arbitrary
headroom; a concrete adapter owes a finite bound and valid addresses.
No fixed byte cap, red-zone-only rule, leaf requirement or ban on
tables applies. No asynchronous interference.
Private state need not be restored once its lifetime ends. Stack-growth
rules still apply. Read-only runtime data (including resolved linkage and
stack guards) may carry no input advice. Include all transitively executed
work. Do not require clean upper YMM lanes or a particular store sequence;
a replacement must provide ordinary ordering to its caller.

# Time

A model, a workload and a proof scope are independent choices. A model
level describes **which executions can meet a deadline**, not how close
the answer is to a particular chip.

| Level | Model | Question |
|---|---|---|
| 0 | Information | Which input distinctions matter? |
| 1 | Traffic | How many transfers must cross an interface? |
| 2 | Instruction count | How many instructions execute? |
| 3 | Serial price | What is the sum of individual prices? |
| 4 | Capacity | How much service must each resource supply? |
| 5 | Pressure and span | What do separate resource, dependency and window limits predict? |
| 6 | Joint schedule | When can all events finish together under one legal assignment? |
| 7 | Causal machine | When will a specified policy finish, starting from a specified state? |
| 8 | Implementation | When does a particular clocked hardware design finish? |

A timed chip is an experiment, not the next theorem. Tiers need not
predict increasing numbers. Reserve "refinement" for a proved comparison.

## Joint schedules

The trace is the whole priced execution. Lower it to a finite list of
jobs. Each has a release tick, incoming edges and a finite choice of
routes. A placement gives one start tick and one allowed route to **each**
job. A route has positive duration and a multiset of reservations.
Each reserves a quantity of one resource at a nonnegative offset strictly
before completion. Several reservations can occupy a pipe for several
ticks. Latency need not equal occupancy. Issue, dispatch, address, data
and retirement can be separate jobs; the lowering says which.

Time starts at zero. A job with start s and duration d completes at s+d.
An incoming edge names a job, its start or finish, and a minimum lag.
The named time plus lag cannot exceed the consumer's start. Every start
respects its release. Sum all reservations at each (resource, tick),
including duplicates. No sum may exceed its supply. There is no implicit
port, instruction order, data dependence or free last operation. The
target must account for the entire trace, including independent work.

* **Latency:** one invocation, no predecessors in earlier invocations.
  Finish by D means all jobs complete by D. The optimistic price is
  the least such D, zero for an empty execution.
* **Initiation interval:** specify a repeated trace and its inter-call
  edges. In a periodic schedule of period P > 0, every job repeats P
  ticks later. An edge back k invocations adds kP to the consumer's
  available time. Charge reservations modulo P, including simultaneous
  uses from overlapping invocations. Offsets may exceed P. This proves
  feasibility for identical repetitions at that period; excluding
  shorter periodic schedules alone does not exclude nonperiodic ones.

For a fixed latency deadline the alternatives and start ticks are
finite. A solver may propose placements. Replay checks the assignments,
edges and capacity sums, not the solver's verdict. A set of nonnegative
prices on resource ticks bounds every legal assignment: the total
weighted reservations cannot exceed the total weighted supply. A lower
bound on the former can refute a deadline even when each resource's
whole-trace demand and the longest dependency path fit separately.

One exact capacity check packs the whole ledger into a natural number.
Map each (resource,tick) to an exponent. In radix b, add the amount
times b to that power. Require the sum of all amounts strictly below
b, ruling out carries even if every reservation collides. Check each
used digit against the supply of the requesting cell. Exponent
collisions can reject a valid schedule but cannot accept an overload.

For a fixed graph, form a domain per job from all its allowed
placements finishing by D. Discard a choice if an incoming edge has no
supporting source in its current domain. In the opposite direction,
discard a producer if a named consumer has no support for that edge.
A refutation may repeat either rule, exhaustively split a domain, or close a branch by assigning
nonnegative resource prices and a floor to each job. Every remaining
choice must pay its floor, and the floors must sum to more than supply
at those prices. An empty domain can pay an arbitrarily high floor.
Check both sides of every split. This does not enumerate programs.

## Separating examples

One producer occupies its port at tick 0 and releases three consumers
after two ticks. They each need one tick on either of two other ports.
The independent path and service bounds fit three ticks. A joint
schedule needs four: by tick 3 only one issue tick is available to
the consumers.

Two jobs each need two ports for one tick. The first chooses AB or CD;
the second AC or BD. Sending half of each job down each route uses each
port once. An integral schedule needs two ticks: every pair of choices
intersects. One split on the first route exposes a capacity cut.

A fully pipelined job occupies its only port for one tick and returns
after 240. Independent copies can start every tick. Requiring the previous
result before each start raises the minimum period to 240 without
changing the isolated latency of the operation.

## Deadline certificates

For the specified workload the clock defines a predicate "trace can
finish by D". An infeasible trace has no finite price, not price zero.
Admitted implementations must have finite schedules on all legal runs.
Witness and rivals face the same lowering and clock. Prove:

1. The witness is admitted and implements the contract.
2. Every legal witness run admits a plan finishing by U.
3. Every admitted correct implementation has a legal run for which
   **every** plan finishes at or after L.

If L = U this excludes a cheaper worst case. It does not assert a
unique program, a pointwise minimum or a physical speed guarantee.
Ruling out schedules of just the witness proves a different theorem.
A relaxation for (3) must account locally for the rival's operations or
exhibit a simulation; do not assume a global budget for the answer.

One clock refines another if every deadline met in the former can
also be met in the latter, possibly by a different plan. This transports
lower bounds, not attainability. Recheck the witness and totality after
adding constraints. A causal policy that always produces legal schedules
is one possible refinement. A fitted price or a changed workload is not
one by default.

### From schedules to a policy

A controller starts in a fixed state. At each tick it receives only the
observation exposed at that tick, updates its state and chooses the job
indices and routes to start. Equal observation prefixes must give equal
decision prefixes. A controlled plan must be legal and reproduce all of
its decisions, including empty ticks. This yields a refinement. For a
level 7 claim also justify the observation boundary and initial state,
show that the controller always produces a legal terminating run, and
price any recovery and stall time through the stated completion event.
A controller given tomorrow's trace is not causal.

### A common controller

Fix an observation stream per execution. A proposed family of plans
(one per execution) can be realized by a single deterministic controller
with unrestricted private state **iff** equal observation prefixes
through tick t imply equal issues at t. Necessity is causality. For
sufficiency remember the entire prefix and use the issue of any
compatible execution. This existence test is independent of whether
the policy is economical. For a finite family with decidable observation
equality, a concrete lookup policy can take the first match.

Deadlines can separate joint scheduling from causal control. A job
must start at tick zero to meet deadline two. Choose one of two
units, reserving it at ticks zero and one. At tick one a request
appears for one particular unit for that tick. Even knowing both
possible suffixes, an arbiter that cannot yet see which arrived
cannot guarantee two. Three ticks suffice. Each realized trace has
a two-tick schedule in isolation.

### Reservation machine

An offer names producers by stable identifiers. A requirement tests a
producer's start or finish plus a nonnegative lag. A request gives an
ordered list of alternative bundles. A bundle starts every named job
in it together and reserves the union, **with multiplicities**, of their
route demands. This handles atomic issue groups without placing ticket
jobs before their users by time or by fiat.

The initial queue, scoreboard and reservation table are empty. At
tick t append just that tick's offers. Scan from oldest to youngest.
Skip an unready request. For a ready request, take the first bundle
whose reservations fit, or skip it if none fits. Add its assignments
and reservations immediately; a later request in the scan may use
a start event from this tick. Keep skipped requests in order for
the next tick. There is no backtracking. The input is a stream of
arrivals, not a whole trace or an optimum schedule. No job depends
on the size of the eventual trace, even through its identifier.

A finite run drains when all arrivals are exhausted and the queue is
empty. Require a bijection from its issued jobs to the jobs of the
underlying joint clock. Check that the exact placements obey the
original legal-plan predicate. Wait for every completion. Missing or
extra assignments, deadlock and illegal placements cannot satisfy a
deadline. Further empty ticks do not change a drained trace.

For a timed result give the observation source as well as the policy.
One can grant every competitor **any** policy, including foresight,
provided it realizes a legal joint plan. A lower bound in this
relaxation and an attained upper bound on the deterministic machine
suffice. This avoids assuming that every combination of rival
instructions has already been implemented in the policy simulator.

## Timed information

A hard family exposes independent cells K with values V and observes
result cells J of the same alphabet. Other entry information is fixed.
An observation can suffice to copy a value without being early enough
to **change** it. Use the following relaxation, independent of the
witness instruction vocabulary.

A path is a finite list of nodes with named predecessors. A node has a
packet of signals, each a function on the family. At a reference input,
justify the path by local rules. There is no deadline or global read
budget in these rules.

* A probe has at most w input keys on this path. When its predecessor
  signals agree, agreeing on these keys preserves its packet. Even
  without that agreement on keys, each changed signal must be a literal
  reply or belong to a declared small alphabet (e.g. sign fill). Address
  and forwarding choices must be represented in predecessors.
* Computation and control can combine arbitrary amounts of data.
  Equal predecessor packets give equal signals. A choice affecting
  which path is followed has a successor using the choice. In particular
  deciding whether to continue or return must resolve before the chosen
  continuation. A plain unconditional return need not wait for the data
  path. The invocation still pays for both.
* An emission has w lanes. A lane carries a fixed literal or a fixed
  signal of a predecessor. Any transformation, including a value select,
  must have been paid upstream. Whether an output cell receives a lane
  and which lane it receives may depend arbitrarily on the predecessor
  packets. At most w distinct cells can receive a value on any input. An emission itself supplies no further variable signals.
  Consumers of scratch, aliases and forwarding must trace the actual
  sources, including address and selection dependencies.
* While the control signals agree, some return must be possible with
  every observed cell retaining its initial value unless some emission
  targets it. Last offer in path order wins, independent of issue order.
  No correctness of that answer is assumed.

Each node needs a legal slot. Predecessors must finish before use.
A target may impose an extra delay from a source to a non-emission
consumer. The relaxed transfer to an emission pays no such delay.
Further ordering edges, release times and reservations can restrict
the schedules. Projecting a concrete competitor requires accounting
for every way an input can affect its answer. A missing fast path,
including a fused read and transform, invalidates that projection.

### Two cuts

Consider completion by D. Let F be the earliest probe completion.
A probe is early if there is time for it to feed a transformation and
then an effect. The first cut prices enough resource ticks to pay for
all such keys. If their number is too small, change one missing key.
All control and processed signals consumed by completion are unchanged.
A literal bypass can still carry a new value.

To check this locally assign each form a nonnegative transit allowance
A and a nonnegative tail T ≤ A+1. Count the probe if finish + A + 2 ≤ D. Each
edge from f to an ordinary emission g with lag L must have
L + duration(g) ≥ 1 + T(f). Control choices have zero tail.
If g is not an emission require L + duration(g) + T(g) ≥ 1 + A(f).
Thus every node with finish + T < D has stable predecessors if it is
not an emission: each predecessor finishes early enough even with
its transit allowance, so induction applies. This includes a late
adaptive read: its choice of keys is stable even when the bytes are
not. These allowances are proof variables, never delays added to a
schedule.

For one result cell, count a fixed initial value, one possible old
value per emission issued before F and every old lane value for later
emissions. The second cut bounds this list even if late raw addresses
can steer stores to different cells. On the altered input the only
additional possibilities are literal input values and the declared
alphabet. If varying the missing key requires more distinct results
outside those possibilities than the list can hold, the deadline is
impossible. The cuts are over the **same** schedule. The first counts
when answers can be transformed; the second defeats a codebook of
previously prepared answers.

An exceptional emission can bypass the tail test. Grant it arbitrary
results. The price is a separate list of exceptional destinations for
each altered input. Its length cannot exceed the sum of exceptional
emission widths. One useful test changes many unseen keys together:
require the same new value outside the palette in more destinations
than the exceptions can cover.

Dropping the deadline gives the ordinary traffic cut. Agreement on all
probed keys fixes the signals by induction, hence fixes control, selected
lanes and the last-writer result. A sensitive key must occur. Every
observed cell which changes on the reference run must be targeted by
some emission. Charge both facts on this same run.

### Fixed offers

The mere number of stores can swamp a small alphabet. Instead, erase
every store whose offer could change under a perturbation. The surviving
offers, in path order rather than issue order, leave **one** fallback
value at each destination. Either that is the actual answer, or the
winning offer came from an erased store. It suffices to erase every
store at or after a tick H if all predecessors of earlier stores finish
early enough for their packets to be stable.

Collect the old lane values only at these late stores. When a predecessor
after transit has time to transform data but lacks the normal tail, an
exceptional store can still offer a new value. Count only such stores:
an exception whose possible data predecessors are all live can be
treated as ordinary. Thus each cell has its own palette (one fallback
and all late lane values), plus literals, plus a shared budget of
exceptional destinations. No budget is needed for earlier stores.

### Front ends

Prefix the issue jobs with a list of dispatch jobs. Renumber all old
edges, including invalid references; none can refer to the prefix.
Add gating edges to the issue jobs. Erasing the prefix gives a schedule
of the original graph, without increasing elapsed time or the load on
any resource tick. The same projection works for trains.

## Independent calls

Fix a trace and repeat independent invocations. No state or data may
be shared to save work. Give each call its own intermediates and caller
state; pool the machine's resources. This models independent ready work,
not a stream of dependent results. Caller work is outside the boundary.

A train of n > 0 invocations in P > 0 ticks specifies n independent
one-shot placements with arbitrary offsets. Each placement must be
legal. Fold **all** reservations together modulo P and check capacity
again. This permits any unroll factor; no ordering between invocations
is required. The interval is P/n, in cycles per invocation. With
stationary supplies, the same placements, translated by multiples of P,
serve any finite number k of trains. From first release at zero the
last completion is at most (k−1)P plus the original completion bound.
For a resource of rate r, obligatory service u per call implies
n u ≤ P r. The analogous bound holds for any finite batch finishing
by P; this part of the exclusion needs no periodicity.

### Response at a sustained rate

In a **paced** train every copy names a release tick. Schedule its
entire trace relative to release. Require completion by the same
relative deadline D for every copy. Translate each reservation by that
copy's release, pool the reservations and check supply modulo P. Choose
any positive period, number of copies, release times and routes.
Releases may coincide. There is no input spacing assumption. This is
a stronger promise than finding a fast isolated schedule and a dense
train separately.

One exclusion technique uses two prices. Each prices an issue-tick
resource by a nonnegative integer. Say the high price can pay at
least the low price on every route. Charge each copy high in its
first h ticks and low for the next l ticks. If its jobs must pay
at least B, and supply per tick is worth at most L at the low price
and L+E at the high price, an isolated execution needs

    B ≤ h(L+E) + lL.

In a train price a tick high if **any** copy's high window covers it,
low otherwise. There are at most kh high ticks even if the windows
wrap. This pays all k bills, so

    kB ≤ PL + khE.

The proof also works with a different high window hᵢ per copy:
replace kh by ∑hᵢ. A copy's response is its last completion tick
relative to its own release. Let F be the sum of these responses
(flow time). A supporting price (a,b,c) proves ck ≤ aP + bF for
every paced train of a hard trace of every correct rival. A witness
on the line must attain P, F and any advertised maximum response
**together**. For positive a and b it is impossible to improve either
interval P/k or mean response F/k without sacrificing the other.

### A frontier of implementations

A point is (single-call latency, independent-call interval). Two
different schedules of **the same trace** may attain its coordinates.
This is not a promise of bounding individual response times while
sustaining that rate.

* Supply one admitted correct implementation per point. Every legal run
  must fit the latency and have a train meeting the stated interval.
* For every admitted correct implementation with finite single-call
  schedules there must be a legal run such that every achievable pair
  for that run is weakly dominated by a listed point. This test grants
  that run its own choice of latency schedule, train and unroll factor.
* No two distinct entries may dominate one another. Compare rational
  rates by cross multiplication.

These are worst-case guarantees over traces, including repetitions of
a single hard trace. They are not an average over mixtures of traces.
A more permissive model transports exclusion to any refinement which
preserves finite pricing. Replaying the same points under a stricter
model establishes the whole frontier for every model in between.

### Straight-line interpretation

For pure fixed-width maps a symbolic execution may retain an expression
for every lane. A wire names the producer, lane number and expression.
A checked tape verifies every wire against an earlier definition.
Reads introduce the selected keys, binary operations combine selected
lanes, stores route wires to distinct destinations, and return has no
output packet. Predecessors are precisely the referenced producers.
Symbolic readback uses last-writer order. A checked output expression
must evaluate to the observed result on arbitrary input; computing a
matching expression without checking the links does not establish
admission. This interpreter is a way to supply a witness, not the rival
vocabulary.

## Neoverse V3 discrimination experiment

Use a single Graviton5 vCPU, hot data, 16-byte-aligned transfers. Count
user cycles and retired instructions with pinned, unmultiplexed perf
events. Rotate case order. Each sample runs 32768 iterations of a
32-way unrolled group, after a warm-up. Keep all 27 rounds; compare the
median cycles per group. The pilot is for choosing between models, not
a holdout. Each group is a word: P = LDP X pair, X = LDR X,
Q = LDR Q, S = STP X pair, T = STR Q. Vary the ratio and order. The
regions issue independent transfers with distinct input and output
ranges; do not infer single-call latency from their throughput.

Let p count P, l count P+X+Q and s count S+T. Test these optimistic
resource floors, in cycles per group, before interpreting any of them
as an issue rule:

* three loads: max(l/3, s/2, (l+s)/4);
* two pairs: additionally p/2;
* shared load credits: instead of l/3 use (2l+p)/6.

These hypotheses come from the V3 optimization guide, sections 2–4.
Two X pairs per cycle as a sustained rate does not specify what may
issue beside a pair in one cycle. Preserve the raw measurements.

The address follow-up separates instruction order from address stride.
The pilot advances by 16 bytes per instruction modulo 512. Test dense
counters per base, repeated fixed load offsets with dense stores, and
one extra 16-byte skip per group. With dense counters also group four
copies by instruction and permute the same multiset. This is still
calibration, not validation. An observed rate above a posited capacity
rules out that capacity for the workload; a slower rate alone cannot
establish a stricter upper bound.

## AArch64 / Neoverse V3 / issue-v1

Target Linux AArch64 with 128-bit Advanced SIMD and 128-bit SVE.
Warm code, ready arguments, predicted return, L1 data. Tick 0 starts
dispatch; the last completed job ends the invocation. A store completes
at modeled store execution, not at global visibility. Count the return.
All times are integer core cycles. Take an optimal legal schedule,
not the allocation chosen by the real out-of-order engine.

### Execution

| Form | Delivery | Reservations at issue | Role |
|---|---:|---|---|
| GPR load | 4 | load, address, result | Probe ≤8 bytes |
| GPR pair load | 4 | load, address, pair, 2 results | Probe ≤16 bytes |
| Vector load | 6 | load, address, result | Probe ≤16 bytes |
| GPR store | 1 | store, address, store data | Emit ≤16 bytes |
| Vector store | 2 | store, address, vector 0 or 1 | Emit ≤16 bytes |
| Predicate store | 1 | store, address | Emit ≤2 bytes |
| Integer | 1 | simple or multi | Compute |
| Vector | 2 | any vector pipe | Compute |
| Choice | 1 | branch | Path decision |
| Return | 1 | branch | Leave |

Per tick: 3 loads, 2 stores, 4 addresses **jointly**, 2 store data,
6 simple, 2 multi, 4 individual vector pipes and 3 branches. Dispatch
in program order, permitting same-tick issue. Each normalized operation
uses one of ten dispatch slots. At most six loads and four branches
dispatch together. This is optimistic, not a complete MOP/µOP mapping.
Give out-of-order issue perfect renaming, unlimited queues and no extra
cache, alignment, forwarding or retirement penalties. Dispatch jobs
finish in one tick. A launch edge orders consecutive dispatches; each
issue needs its own dispatch to have started. Independent invocations
can interleave.

Three hypotheses differ only in load issue limits:

| ID | Pairs per tick | Result slots per tick |
|---|---:|---:|
| open | 3 | 6 |
| pairs | 2 | 6 |
| ports | 2 | 4 |

Open gives a scalar pair the same capacity as a Q load. Pairs reads the
guide's peak X-pair throughput as a cap. Ports also limits the number of
simultaneous load results, counting two GPRs for a pair but one result for
a Q load. The last is a hypothesis motivated by mixed-load measurements,
not an identified physical register bank. Address-dependent losses in
the pilot are not modeled. Keep all three predictions.

True data and address inputs name their producers. Except as follows
a dependent can start on producer completion. From a vector load to an
integer operation, choice or return, add two ticks. From vector compute
to a GPR store, add one. Other fabricated combinations for rivals can
use the most favorable legal route. In particular raw replies can steer
an emission immediately. Normalize zero-latency moves, byte permutations,
zero fill and sign fill as literal wiring (extra alphabet 00, FF).
For a charged literal transfer keep its job and pass along the original
data source; do not use that job to hide a dependency. A move cannot
synthesize an arbitrary new byte. A vector result can immediately feed a
one-tick predicate store. Project a 128-bit SVE predicate load (two
bytes) to the faster GPR probe. That narrow store is real, not a full vector store.

### Scope of the projection

Rates, operand classes and the latency hypotheses are informed by Arm's
[Neoverse V3 guide](https://developer.arm.com/documentation/110079/0002),
issue 4, §§2–4. They are laws of the models. Neither guide tables nor
the experiments certify these laws for arbitrary hardware executions.
The checked competitor is a locally accounted path in the timed
information machine. Project helpers, implicit traffic, combined forms,
memory dependencies, control and clobbers as well as explicit loads
and stores. Split larger operations into charged pieces. Give private
computation arbitrary fan-in and functionality in its domain. No path
can read input through instruction fetch, reuse another invocation's
answer or choose a new payload for free. In particular:

* Reading 16 bytes at GPR latency needs a pair slot or multiple smaller
  probes. No load returns a newly computed byte at load latency.
* Producing a new GPR byte from a vector reply costs at least three
  ticks. Two-tick transfers are literal. Vector arithmetic takes at
  least two ticks from a load; fast accumulate forwarding does not
  consume a fresh load at its recurrence latency.
* A material path decision, including a value-dependent exit, precedes
  its selected continuation. Predicted instructions may not turn an
  uncharged raw value into an arbitrary choice of final payload.
* The interpretation of all code outside the witness decoder as these
  nodes, including its dependencies and issue costs, is an explicit
  assumption. A counterexample to any bridge law narrows the machine
  claim; it does not refute the result about that model.

### V3 service cuts

For a six-tick deadline use zero transit and tail, F = 4 and no
exceptions. Only loads at tick 0 can feed a transformation: at most
48 bytes. Each of the first four ticks offers at most two old values
per output cell, the last two at most 32 each. With the initial value
that is 73.

For nine ticks use transit 2 on vector loads and tail 1 on vector
computations, zero otherwise. Count every old lane value (F = 0).
Treat the two-byte predicate store as exceptional: a vector comparison
can supply a new predicate after two ticks and the predicate store
takes only one. A vector load cannot otherwise supply a new output
value by this deadline. Let L, W and P count load, store and GPR pair
load jobs. At most 8(L+P) early bytes can matter. Each exceptional
byte displaces seven other bytes of nominal store capacity, since its
job carries two rather than sixteen. A train of n invocations in t
ticks needs n(L+W) ≤ 4t, nP ≤ t times the pair limit, and n(L+P)
≤ t times the result limit.

## Symmetric difference of two 256-row bitmaps

### Bitmap function

| Rule | Obligation | Reason |
|---|---|---|
| Inputs | void f(unsigned char *dst, const unsigned char *a, const unsigned char *b). Each span is 32 bytes, 16-byte aligned and nonwrapping. Destination is disjoint from both inputs. The inputs may overlap. Read the inputs, write the destination. | Two immutable masks and one output. No padding or initialized destination is promised. |
| Result | Replace precisely dst[0..32) with the bitwise XOR of the input spans. | A row belongs to exactly one input. |
| Charge | All jobs from dispatch through completion, including return. Compare worst-case latency and independent-call interval. | An isolated reply and a stream of ready calls can prefer different implementations. |

### Bitmap function on AAPCS64

| Rule | Obligation | Reason |
|---|---|---|
| Arguments | X0 is dst, X1 is a, X2 is b. Return via the incoming link, with no register result. | Linux base PCS. |
| Projection | Input memory, all output bytes and the ABI's exit view. The checked leaf may use X3–X17, V0–V7 and V16–V31 as scratch. This decoder limit does not constrain rivals. | No surviving value depends on the scratch registers at entry. |

### Witness machine

Decode little-endian A64 words from the symbol entry up to and including
the sole final RET X30. Accept unsigned-offset LDR and STR of X or Q,
nonnegative signed-offset LDP and STP of X or Q with no writeback,
unshifted EOR X and EOR V.16B. Scratch destinations must be in the leaf set above;
there is no operand interpretation of SP or ZR. Address loads through X1
and X2 and stores through X0. Reject out-of-span accesses, repeated
destinations of a pair load, and undefined data operands.

An X value is eight consecutive bytes, a Q value sixteen. The low-address
word goes to the first register of a pair. EOR combines corresponding
bytes. Give each defined lane a wire; overwriting a register replaces its
wires, not earlier uses. An X pair load issues one 16-byte probe, an X pair
store one 16-byte emission. A Q pair becomes two adjacent Q accesses.
The two pieces are independently schedulable in this model. Each scratch write is outside the preserved
state. The only control change returned to the caller is resumption at
the link. The machine projects away dead registers; leaving a field
unchanged in a representative is not a preservation promise.

### Exclusion experiment

Give the inputs separate addresses with 64 independent bytes; fix the
old destination to AA. Start with both inputs all FF. Every output
changes. On changing one input byte from FF to the complement of any
value in 1 through 80, the required output there is that value. It is
neither an input byte nor zero or sign fill. This defeats the six-tick
palette, even under open issue.

A train using strictly less than two cycles per call has at most seven
address operations per call. At least four are loads. The at most three
stores have at most 48 lanes in total. Even allowing all those lanes,
choose a value from 1 through 80 not among their old contents or AA.
In turn, change **all** unseen bytes of each input to its complement.
Each such output position must use an exceptional store. With E
exceptional bytes, at most 2E input bytes can escape the early list.
Thus completion by nine ticks requires 64 ≤ 8(L+P) + 2E, while
32 + 7E ≤ 16W. Under ports, faster than two cycles implies L+P ≤ 7
and E ≤ 2, a contradiction. Under pairs, faster than 7/4 implies
L = 4, P ≤ 3 and E = 0, also impossible. Without a latency condition
all three models still require six address jobs and hence 3/2 cycles
per independent call.

### Attainment

| Issue model | Latency | Interval | Symbol |
|---|---:|---:|---|
| open | 7 | 3/2 | xor256_scalar |
| pairs | 7 | 7/4 | xor256_split |
| pairs | 10 | 3/2 | xor256_mixed |
| ports | 7 | 2 | xor256_scalar |
| ports | 10 | 3/2 | xor256_mixed |

The scalar body uses four pair loads. Split breaks one pair into two
loads. Mixed uses vector transfers on one half and scalar pairs on the
other. A NEON-only control can also sustain 3/2 but has a longer path.
The points cover all correct rivals in the stated class. Each pair
of points for one model is incomparable. The proffered trains also
dispatch in call order, wrapping from the last to the first across
the period. The exclusion grants free interleaving. An untrusted solver may
suggest start times and route numbers; a missing job, non-existent
route or inconsistent assignment cannot certify a body.

### Fixed-body forecasts

For measurement also check both minima of each fixed graph, including
the captured Clang output with paired Q loads and stores. Four Q
loads need two issue ticks. All four would have to issue at zero to
finish their consumers and stores by ten; reverse propagation and a
single priced tick refute this for the NEON control. The mixed graph
cannot finish by nine even with unlimited ports; propagate earliest
times to its vector store. For the repeat interval use the graph's
actual transfer counts and a checked train. This exercise concerns a
given implementation, not the implementation-wide exclusion.

### Measured loop

The scored loop contains four copies of a body on four disjoint triples
of bitmaps, SUBS on a private iteration count and a predicted B.NE.
Shift the unsigned byte offsets in each body to name its own data.
Remove RET from each copy. Normalize pair instructions as above.
Execute the copies in order architecturally, with no issue-order
constraint beyond the shared issue model. Renumber the data edges,
add the counter-to-branch edge, wrap the decrement recurrence and
require dispatch order across the period boundary. Compare steady state
only. Both the exact interval bound and a periodic schedule are required
for this loop; do not substitute a function's latency.

Decode the measured bodies, checking each displacement relative to
the declared base slot against the callable program. Check that the
body leaves X15 (the counter) intact, the branch returns to the first
copy, and only the outer setup and return lie outside the loop. The
timing boundary excludes the outer setup and final return. The counter
samples include that fixed overhead, without subtraction. Independently
test the full callable symbols for correctness and report the cost of
a direct caller. A change of boundary is not an accuracy test.

Before collecting the validation set, freeze all five bodies, four
placement rules, issue hypotheses and schedules. Per array the harness
uses 32-byte slots 0–15. In dst/a/b order use:

| Placement | Destination | Left | Right |
|---|---|---|---|
| dense | 0 1 2 3 | 0 1 2 3 | 0 1 2 3 |
| spread | 0 4 8 12 | 0 4 8 12 | 0 4 8 12 |
| rotate | 9 4 11 6 | 0 1 4 5 | 2 6 9 13 |
| alias | 0 1 2 3 | 12 13 14 15 | 8 9 10 11 |

The page offsets of the arrays are 448, 64 and 192 bytes respectively;
alias gives equal low address bits, not overlapping buffers. Run two
fresh launches. Use the pilot counter protocol with four bodies per
iteration. Reject invalid runs (affinity, functionality, missing or
multiplexed counters, missing samples, or retired instruction count
off by more than 500 in a batch). Compute a median of 27 batches per
case per launch. The worst error is the maximum over those medians of
the larger of observed/predicted and predicted/observed. The target is
1.2× on **every** case; do not drop a placement. Also report the loss
of choosing among the bodies tied for the fastest prediction, against
the best measured body on the same launch and layout.

Two diagnostic chains make the next copy's input addresses depend on
words reloaded from both output halves. In one chain leave the right
input pointer independent. Store forwarding and the closing path are
part of the measurements. Neither the raw chain time nor the difference
is the isolated latency certified above.

Register a risk from the transfer-only pilot: mixed may take more than
1.8 cycles even in the dense layout, breaking the 1.2× gate. Split may
also exceed 2.4. In the alias layout low address bits coincide in all
three arrays; the model assigns no penalty. Keep the machine forecasts
unchanged even if these risks materialize.

## Discriminating address effects

These are calibration experiments. Keep the issue-v1 holdouts fixed.
Use the same counters, base addresses and round protocol. A group is
one independent memory operation, a pair, or a triple (listed by the
generator). Separate three possible limits:

* Transaction count: no dependence on the low address bits.
* Banked reads: each aligned 16-byte sector competes with other reads
  of the same bank. Try bank periods of 32, 64, 128 and 256 bytes.
  A bank issues at most one distinct read per tick.
* Shared service: stores also consume that bank. Distinguish a single
  combined port from separate read and write ports.

Compare identical instructions with different strides and phases.
First measure streams with four offsets per operand and vary their
spacing. Then use two independent arrays and a third for stores; shift
only the second array or the store, keeping their stride fixed. Vary
the number of distinct addresses, up to and including exact duplicates.
Repeating one address can allow coalescing and cannot establish service
for fresh data. A proposed limit is refuted by a faster sustained rate,
not established by a slower one. Report departures as well as fits.

### Transfer size and reuse distance

A follow-up isolates sustained traffic to a pair of 16-byte sectors.
Here a group spans one, two or four adjacent sectors per operand. Use
vector singles or paired Q instructions. Vary the distance between
groups (32 or 128 bytes, 64 or 128 for four sectors), and issue runs of
2–24 distinct groups before repeating an address. For two sectors also
measure the actual XOR with and without pairing, phase shifts of the
second input or output, and separate versions with both halves loaded
before the other input or with corresponding halves interleaved.
Include the stores in the measured group. Do not use the calibration
to infer CPU mechanisms unique to these sequences.

### Address sharing

Split pairing of the input loads from pairing of the output stores.
For eight disjoint triples, step each array by 128 bytes. Put the
first input at relative offset 0; put the other arrays at offsets
0, 32, 64 or 96 modulo 128. Also run dense groups stepping 32 bytes.
Each operation reads four Q registers, writes two, and optionally
computes the two XORs.

An address slot per 16-byte beat implies at least 6/4 = 1.5 cycles.
One slot per paired store or one slot per paired load instead permits
4/3 cycles under the three-load limit. When testing either saving keep
the other operation unpaired. A rate faster than 1.5 refutes the
unconditional six-slot floor for that case. Pairing can also alter
instruction count and scheduling; failure to beat the floor does not
identify how many slots were used.

### Sector phase

Fix the destination as the origin. A configuration is the pair of
relative input offsets in units of 16 bytes modulo eight. For a subset
of configurations rotate the three spans together by one sector before
generating code. This interchanges 32-byte alignment of the destination
without changing relative banks. Test the paired store and the two
independent stores. A shift that leaves the multiset of relative banks
unchanged tests the sufficiency of a bank-only refinement. Where the
aligned destination and sector model disagree, check variation with
the number of distinct groups. Use eight groups for primary comparisons.
Leave other configurations unseen until the next forecast is frozen.

## Calendars

An address, the data it supplies and the service it consumes need not
be the same unit of work. For example, an instruction may calculate
one address, transfer two pieces of data and occupy two banks.

A **packet** names users (job indices), a list of location tags and
a list of setup resources. It contributes one job of duration one,
reserving one unit per tag on its mapped resource and one unit per
setup entry. All users and the packet start together. Express equality
by start edges in both directions. Multiple packets may name a user;
repeated tags are repeated reservations. Erasing this calendar leaves
a schedule of the original jobs, also for pooled trains. A constraint
on a packet must hold in the same placement as all other constraints.

Map observations and changed cells to tags. Require local coverage:
on the reference path a tag for each probed key and each targeted
output must appear among the packets. The location of an occurrence
may not be reassigned to a different tag. This rule alone does not
require any particular observations or outputs. If replay establishes
that a list of distinct tags is compulsory, the count on each mapped
resource is a service lower bound, independent of the number, packing
or execution order of the packets. This counts a tag only once even
if many keys need it. Do not add read and write counts for a shared
tag unless they require distinct service.

### Endpoint certificates

For one metric at a time, require a correct admitted implementation
with an upper bound for every legal run. For each correct admitted
rival with finite single-call schedules, exhibit a legal run where
every train meets the rate floor. An interval is P/n, compared by
cross multiplication. No restriction to periodic launches in program
order or to a particular unroll factor is imposed in this exclusion.
The latency and interval optima may use different programs. Two such
certificates do not by themselves identify a Pareto frontier.
If one implementation reaches both minima and the two exclusions hold
on the same hard run, the frontier consists of that one point.

## AArch64 / Neoverse V3 / banks-v1

Use the issue-v1 forms, dependencies and dispatch rules. Drop the
four-address rule on normalized beats. There can still be at most
five beats per tick (three loads and two stores). The revised limits
concern packets rather than individual beats:

1. Four memory packets can start per tick. Each normalized load or
   store needs one packet. A paired store of Q registers may group
   both store jobs in a single packet. Both vector store data jobs
   still consume service. There is no discount for paired loads.
2. A bank supplies one aligned 16-byte sector per tick, shared between
   reads and writes. Sector index is address divided by 16, bank is
   index modulo eight. A packet for either half of an aligned bitmap
   reserves its bank at issue. A two-sector packet needs both. Queuing
   and delayed writeback are not simulated.
3. Price fresh service. Distinct invocations require distinct sectors
   even if their addresses agree modulo 128. A memory controller
   reusing a line, broadcasting the same read to several calls or
   merging stores across calls is outside the rate experiment.

These are idealized rules, not a claim of L1 circuit identification.
The eight-bank and paired-store hypotheses come from the calibration
sweeps. Do not infer alignment invariance for silicon: in particular
a 32-byte store crossing a cache line can be far slower. The register
limits still have three profiles. Test whether both marginal minima
survive even with pair and result-slot restrictions relaxed.

### Bitmap phases

For the 32-byte function, compare **same-phase trains**. A phase is
the ordered pair (A,D-relative; B,D-relative) of input starts in
16-byte sectors relative to the destination, reduced modulo eight.
All invocations in the experiment have the same absolute residues.
Renaming the banks by a common rotation does not change the cost.
This covers all 512 triples of aligned residues, reduced to 64
relative arrangements. A contiguous stream generally changes phases
of the physical banks from one group to the next, even when the
relative arrangement is unchanged. Do not price it as a same-phase
train. Each placement class includes separate input spans; an
optimization only for equal input pointers cannot win the worst case.

Use a separate tag for each logical span and half. A touched key or
target must have a packet bearing its tag. Give rivals freedom to
coalesce repeated uses of a tag and to choose the paying user,
but require routing to the actual bank. For the packet count grant
any grouping of two vector stores, even without an A64 encoding.
Service on scratch or on unrelated data cannot count as reading an
input unless it represents the actual transfer from that input.

At the hard input every tag is required. If b is the greatest number
of the six tags in any one bank, any train takes at least max(b,4/3)
cycles per call. The second term counts mandatory load beats; neither
term relies on address, pair or result-slot ceilings. The six-tick
cut for latency survives separately. These arguments exclude faster
rivals on the same run.

### Spatial schedules

A scalar function can dispatch ten operations at tick zero and RET
at tick one, load both halves of A at zero and both halves of B at
one, execute four EORs at five and store both halves at six. The
relative phase is immaterial. At interval two, delay each store that
collides with A by one tick. With a triple collision store at eight
and repeat every three ticks. In the clear case the scalar interval
is two under the four-result hypothesis; any completion within nine
ticks requires at least two cycles per call under this hypothesis.
A fourth store already forces that rate; otherwise use the nine-tick
cut and count results instead.

With six distinct banks a paired vector function can run three
independent calls in four ticks. Start three of the four loads of
call i at tick i. Start the remaining one at tick three, choosing a
different deferred load in each call. Two vector operations per call
can run on pipes 2 and 3 while its paired store uses 0 and 1 at a
different tick. The two pressure groups are simultaneous: each tick
has three loads, leaving one setup slot for the paired store.
The paired vector function also has schedules attaining the minimum
interval in the other two classes.

### Causal single-call clock: queue-v1

Use the reservation machine with banks-v1 ports. Start with one
decoded, straight-line block available, up to 16 normalized beats,
including the exit. Time begins at dispatch. Fetch from a cold cache
is outside this experiment. The block's instruction fields, entry
addresses and hence banks are public at tick zero. There is no
branch on data, indirect address or speculation in the timed block.
The return resumes at the entry link. Prices include all dispatch
stalls, waiting, issue and drain through completion. The scoreboard
has room for the block, including the result of every instruction.
A ready younger operation can bypass an older blocked one.

For each beat in order submit its dispatch then its execution.
A dispatch depends on the previous dispatch start, execution on
its own dispatch start and the finishes of its producers with the
same lags as in banks-v1. Submit a memory packet and all its users
as one execution request at its last beat. Use the route order of
issue-v1 (lower numbered vector pipe first, simple before multi);
try the Cartesian product in user order. Number dispatch, execution
and transaction of beat i as 3i, 3i+1 and 3i+2, using the first
beat's number for a shared transaction. Renumber only for the
joint-schedule check, after all decisions.

The policy is for predecoded blocks whose addresses are known at
entry. In the exclusion game every rival can instead use **any**
banks-v1 schedule on its path, even with oracle access. No block
limit, direct-address or branch restriction applies to that side.
This tests whether one causal implementation matches even that
lower bound. It makes no latency prediction for physical silicon.

The difference can affect code selection. Exchange only the second
and fourth loads of the scalar implementation. At relative phase
(0,1) the loads now request banks 0, 2, 1, 1 in that order. Two
paired scalar loads exhaust the four result slots. Oldest-ready
empties banks 0 and 2 together, leaving a collision in bank 1.
The joint clock can instead start one bank-1 request each tick.

### Twelve-group validation

For each absolute triple in units of 16 bytes modulo 128, test the
scalar body and the paired-Q Clang body on a same-phase train. Use
twelve disjoint triples, stepping by 128 bytes in each array. Repeat
the same twelve groups on hot data as an approximation to a longer
stream of independent sectors. This is a test **of** the fresh-service
assumption; it does not establish that reuse is absent. Normalize by
32-byte outputs, not by instructions or transfer beats.

The linked loop has twelve copies with RET removed. Change only
the base registers and immediate displacements. Precompute bases at
+512 and +1024 for each argument and protect the counter and all nine
bases. Check the word encoding of the setup, all relocated instructions
including their pairing, SUBS, B.NE and RET. Test every call and loop
against bytewise XOR. Measure with the same counter and rejection
protocol as the four-copy validation, with no subtraction of fixed
setup overhead. The clock predicts steady state.

A template of n = 1 or 3 consecutive calls occupies P ticks, n dividing
twelve. Check dispatch order including across periods. Reserve space
for SUBS and B.NE even after every template, dispatching both at tick
P−1 after all calls in program order. Issue the decrement then and
the branch one tick later, with a predicted backedge. Counter updates
are at least a tick apart. Price the whole placement, including
competition between calls, the loop controls and overlapping periods.
Retaining the unused return reservations is a conservative construction
of a schedule. Thinning it to the actual code releases all the returns
and all but the last loop control of each twelve. A lower bound on the
loop must not rely on deleted work: count the four loads, the six
locations and, in the scalar case under ports, eight load results.

Freeze both schedules, the worker and all predictions before collecting
two fresh launches. Compare all 1024 cases per launch with their
banks-v1 ports forecasts. Use the same 1.2× maximum median error test
and report the worst choice among tied winners. Also stratify by
whether the destination crosses a cache line, and separately identify
relative placements not in the pairing or sector-phase calibration.
Count rotations as measurements, not independent processors. The
compiler and scalar bodies here are placement tests of known code,
not held-out instruction families.

## XOR on 4,096 rows

### Wide bitmap function

| Rule | Obligation | Reason |
|---|---|---|
| Inputs | Two 512-byte bitmaps. | One bit per row. |
| Result | Write their bytewise XOR into a third bitmap. | Symmetric difference; no cardinality or compression. |
| Charge | Complete the call through RET on banks-v1, ports. In addition to isolated time and interval, optimize interval at a given maximum response time. | A dense stream may have individual response deadlines. |

### Wide bitmap function on AAPCS64

| Rule | Obligation | Reason |
|---|---|---|
| Arguments | X0 writable destination D, X1 and X2 readable A and B. Three nonwrapping 512-byte spans. Inputs may overlap; D disjoint from both. Read no padding. | Ordinary out-of-place bitmap operation. |
| Placement | 16-byte alignment. Relative to D, one input starts at offset 0, the other 64, modulo 128. | Includes 64-byte-aligned spans with inputs on opposite line parities. The two relative layouts can rotate together. |
| Projection | Same as for the 32-byte bitmap, with 512 cells. Require all observations, all changed locations and all packets to be charged. | The mixed scalar/vector witness uses the same decoder and ABI; rivals may use arbitrary accounted forms. |

Use the same bank normalization and fresh, independent calls as in
banks-v1. Optimize each admitted relative layout. XOR is a function
contract, not permission to choose the output representation.

### A response cut

Run the competitor on two all-ones inputs. If the deadline is h+9,
charge 16 per load in the first h ticks, then 8 per load-result
slot in the next four ticks. At most 48 then 32 bytes per tick fit.
This bill must reach 1,024 bytes:

1. Ordinary wide probes must issue before h. Fast probes have through
   h+3. Use the nine-tick transit and tail test. All offers before
   h+6 are fixed. Later offers contribute at most 96 lane values per
   cell in addition to its single fallback.
2. On one side at a time change **all** missing bytes. At each
   position choose a result from 1 through 127 outside its palette and
   set the new input byte to its complement. No new byte is a literal
   source of any chosen result. Such an output must be exceptional.
3. Only predicates issued at h+8 can escape: at most four output
   bytes. So at most eight input keys can be missing. If any wide
   probe issues at h, it pays those eight through its result slot.
   Otherwise weaken wide transit to one and use zero tail. This changes
   no observed key and admits no exceptional output.

The bill implies a 28-tick isolated floor. Apply it to each copy
using hᵢ equal to that copy's response minus nine. For k copies in
P ticks it gives 1,024k ≤ 32P + 16(F − 9k), or

    73k ≤ 2P + F.

Also 64k ≤ 3P by total reads. These inequalities hold on the same
hard trace for arbitrary unrolling. At peak rate, mean response is
at least 91/3. In particular no program can answer every call in
30 ticks at that rate. Check a single body against both relative
layouts. In addition to the isolated optimum, test the three trains
below. The last should attain the minimum mean **and** minimum worst
response at peak rate.

| Period | Calls | Releases | Responses |
|---:|---:|---|---|
| 44 | 2 | 0, 22 | 29, 29 |
| 43 | 2 | 0, 21 | 30, 30 |
| 64 | 3 | 0, 21, 42 | 30, 30, 31 |

### Wide caller experiment

Freeze the XOR symbol, caller, controls and score before measuring
three fresh c9g.medium launches. Use one pinned thread, hot state,
27 shuffled rounds, 65,536 direct calls per sample. Divide median
user cycles and elapsed ns by calls, without subtracting overhead.
The caller charges three argument setups, BL, countdown and loop
branch. See `calibration/tandem` for the counted paths. Reject timing
overlaps, missing samples, multiplexing or retired instructions off
by more than 500 per batch. Check all destination bytes, guard bytes
and both inputs against the specification before timing.

* Hot: the same three addresses. Test both relative layouts at
  all eight common rotations in 16-byte steps. Put D at byte offset
  0..112; put A and B at D's offset or 64 bytes later. Score the
  mixed function's gross medians against 64/3. One error factor over
  1.20 fails. Record any sub-floor median. Compare with Clang's byte
  loop, the same loop fully unrolled and the 512-byte specialization
  of the dense vector loop. Count wins against all three per launch
  and phase. The code was chosen for joint model time, not caller speed.
* Rotating: at rotations 0 and 16, advance by 512 bytes modulo
  1, 2, 4, 8, 16 or 32 blocks. For the first two sizes this moves
  from 8–9 destination lines to 16–17. A simple transfer of the
  history effect predicts at least a 5% increase in median cycles
  from one to two for every method in these four layouts.
* Dependent: for the same four layouts use the last eight bytes
  of each result to choose the next block of two. Arrange random
  inputs so both callers follow the same alternating addresses.
  Compare to two-block rotation. Expect a larger cost for the chain.
  This includes forwarding and recurs on just one word. It is not
  an observation of the optimal isolated or paced schedule.

These comparisons are diagnostics of the gap between joint scheduling
and real callers. They cannot measure the per-call releases and
completion times inside an out-of-order core.

## Recency of distinct service keys

A FIFO of events and a stack of **distinct** keys answer different
questions. In the latter, promote each referenced key to the front,
removing its old position, and keep only the first c keys. Emit
a miss on a reference not already present. A hit also promotes.
Choose the key and the reference order as part of the model; neither
is defined by the instruction count. In particular, changing commit
order can change this price.

A key last seen with r distinct intervening keys hits exactly when
r < c. Running a finite word twice from empty reaches the same state
as running it once. Thus one warm pass suffices to price any number
of repetitions. On a fresh word every distinct required key must be
charged at least once unless present at entry. The cold bound does
not assume any particular ordering or replacement policy beyond
admitting a new key only on a charged miss.

### A store-history experiment

Test a specific hypothesis on the same hot Neoverse V3 host class as
banks-v1. This is a diagnostic of a missing mechanism, not a time
certificate. Use the twelve-group validation protocol, but vary the
number of inlined copies. Keep successive source addresses 128 bytes
apart. Give each group one destination key: its 64-byte line. Each group
writes 32 bytes entirely inside that line. Evaluate keys in program
order. The pilot set varies unroll, relative address, distinct outputs,
partial-line reuse and store order.

In the scalar loop take H and M from the pilot medians with 12 and
24 distinct destinations respectively, A, B and D at offsets 32, 64
and 0 modulo 128. Given a cyclic word of stores, predict H + (M−H)p
cycles per group. If neither input shares address bit 6 with the output,
set p = 0. Otherwise p is the steady fraction of misses of a 12-key
recency stack. This treats the miss cost as additive; hot data do not
imply zero misses at this interface.

Freeze 18 new words with 26, 29 or 31 groups. For each length use
11, 12, 13, 14, 16 and 20 distinct keys. Choose words that separate
models **before timing them**, not a random sample of programs. Cross
with all 24 ordered placements on three different 32-byte quarters of
128 bytes. This gives 432 cases on each of two fresh launches. Include
the loop branch and counter overhead. On **each** launch require:

* worst ratio of larger to smaller median or prediction at most 1.03;
* strictly smaller mean absolute error in cycles than every alternative:
  8, 11, 13 or 16 distinct keys; no recency charge; no bit-6 condition;
  the last 12 references including duplicates; or a 12-key FIFO of
  admissions. On a FIFO hit leave the queue unchanged. Price the limiting
  periodic orbit from empty, not a finite number of warmup passes.

Report two extrapolations separately, with their own 12/24 anchors:
the scalar loop with A, B and D at offset zero, and the paired vector
loop with offsets 32, 64 and 0. The pilot already suggests failure
outside the main set. The campaigns do not determine a physical
replacement policy or an exact buffer size.

## Named schedules and repeated calendars

A name identifies one occurrence, not an opcode. For an ordered sequence
of distinct names allocate a dispatch job for every name, then an
execution job for every name. Order consecutive dispatch starts. Issue
requires the corresponding dispatch start and every named dependency.
An issue dependency specifies the predecessor name, start or completion,
and a nonnegative lag. A missing name does not denote a ready input.
Resolve these links to ordinary job indices. Use the same placement and
capacity tests as for a flat schedule.

A calendar is a supply of **slots**, not a substitute for these tests.
One way to prove capacity is to inject actual occurrences into a larger
schedule with identical reservations. Reordering and dropping jobs there
is harmless for capacity; edge and route checks still use the actual
occurrences. Two useful constructions for the larger schedule:

* A motif which fits folded modulo P can be repeated m times, translated
  by 0, P, …, (m−1)P, and folded modulo mP. Each reservation can hit a
  given tick at most once. Supply must be stationary.
* A finite motif fitting in W ticks can be placed on nonoverlapping
  intervals of width W inside a period. Gaps need not be uniform.

Calendars can be superposed if their **combined** demands fit. In
particular disjoint resources suffice. Capacity in the pooled calendar
also bounds each standalone placement.

### Reordering the front end

Suppose dispatch uses resources disjoint from execution. A permutation
of named occurrences keeps their routes and links by **name**.
It may use a different dispatch time for every occurrence. Delay all
execution jobs by the same nonnegative amount. This preserves all
issue dependencies and rotates the pooled execution footprint on a
stationary machine. Check the dispatch order, dispatch capacity and
arrival at issue separately. If those pass, the train keeps its rate.

A weighted strip is one way to pack dispatch in any given order. Each
occurrence owns a contiguous ticket of integer width. Lay tickets
end to end and divide the start position by a positive pitch, rounding
down. For resource r charged once at dispatch, let every user own at
least w positions. At most ⌈pitch/w⌉ such tickets can start in a tick:
the first w positions of successive users cannot overlap.

## AArch64 / Neoverse V3 / weave-v1

This clock takes a named stream. Use the forms, issue latencies,
result and pair limits of issue-v1 ports, and the service limits of
banks-v1. Charge each normalized beat for dispatch and execution.
Each memory beat pays for a packet setup and the banks it touches,
except that two reciprocal vector store beats may share one setup,
on the first beat. Both issue together and pay for their respective
sectors. Each memory beat still contributes one to the redundant
five-beat cap. Address bases are ready at entry. A changed pointer is
not ready again until its producer completes. A condition branch waits
for its flag producer. Predict control including loop exits and return
perfectly. Do not serialize later independent work behind the branch.
Completion still requires every job, including the last store.

The objective is the independent-call interval under this single
clock. A stronger witness can additionally bound the time from each
operation's dispatch to its completion, on that **same** train. Any
restriction of schedules that retains the train preserves the minimum.
A bound on residence time is not a count of physical queue entries.
Isolated completion time is a separate objective.

### Dense function

| Rule | Obligation | Reason |
|---|---|---|
| Inputs | Two N-byte bitmaps. N = 512 n, 1 ≤ n ≤ 65535, fixed at assembly time. | Whole panels and a single 16-bit loop count. |
| Result | Write N bytes of A AND B, A OR B, A XOR B or A AND NOT B. No other output. | Replaces a dense Boolean pass without computing cardinality. |
| Charge | Through RET on weave-v1. Minimize the worst independent-call interval. | Count loop control while allowing independent panels and calls to overlap. |

Compute on the entry bytes. Bit numbering is immaterial if all arrays
use the same convention. The mathematical calendar grants L1 service
even at sizes that would exceed a physical cache.

### Dense function on AAPCS64

| Rule | Obligation | Reason |
|---|---|---|
| Arguments | X0 writable destination, X1 and X2 readable sources. Nonwrapping N-byte spans, bases aligned to 16. Sources may overlap. Destination must equal or be disjoint from each. | One sector per Q beat; no partial overlap that can destroy a future input. |
| Projection | Keep memory outside the destination. Replay on original input observations; all timed work has a named occurrence. | Admit changes of algorithm, instruction set extension, order, and scratch space, without free observations. |

Memory in the postcondition is the public projection. Private stack
bytes do not have to be restored. The model prices all allowed
placements. Equal addresses do not waive
a charge. Subtract the first destination sector from all bank numbers
modulo eight.

### Competitors and observation

Use the same clock for every implementation. Require the common
replacement, safety and projection rules. The lower proof grants any
private computation, scratch, access order, control and choice of legal
schedule. It uses only the following relaxation on the experiment with
three separate arrays and fixed other state:

* Attach to each normalized beat the positions in the two original
  inputs it observes. A read observes at most its form's width in
  bytes. No other beat gains original input information. Include
  indirect, implicit and speculative observations used by a result.
* On any input agreeing at all those positions that path can be
  replayed with the same returned output. This does not require a
  fixed probe order across paths. It rules out uncharged advice, even
  advice used only for addressing or branch selection.

Realizing the named stream and this observation law for arbitrary
machine code is a projection assumption. The witness decoder does
not bound the vocabulary of rivals. On a reference input choose both
operands all ones for intersection, both zero for union or symmetric
difference, and ones then zero for relative complement. Changing a
single input byte can change the answer at its position, so the run
needs 2N distinct byte observations. One beat carries at most 16 and
at most three issue per tick. Thus any period P for k copies must
satisfy 64 n k ≤ 3 P.

### Dense witness

Recognize a little-endian MOVZ setting X3 to n, a straight-line panel
of paired Q loads, 128-bit logical instructions and paired Q stores,
then increments of all three pointers by 512, SUBS X3,X3,#1, B.NE to
the panel head and RET X30. The counter reaches zero after n panels.
Use only volatile vector registers; every source must have a current
definition. Track operand order, sector offsets, producers, store
pairing and output expressions. Reject reads of an already overwritten
sector in the panel. Successive panels use the next disjoint offsets;
past stores therefore cannot corrupt a future input even in place.
Execute memory operations in instruction order. Expand a Q pair into
its two consecutive beats. Each load takes 16 bytes from the current
memory and defines one Q register. Each logical operation combines
corresponding bytes of the two current Q registers, in operand order.
Each store changes precisely those 16 bytes to the current register
value. Check bounds at every access. The only flag read is Z from the
last decrement. Pointers and counter have 64-bit arithmetic. The
sequential result and preserved registers must agree with the panel
summary; earlier stores cannot be ignored just because they lie in the
same panel. One lane expression denotes the same operation at all
sixteen positions, with the actual byte read at that position.

### Dense calendar

Three independent calls use 3 n panels of 32 sectors each. Start
panel p's dispatch at floor(64 p / 3), numbering panels from zero.
Dispatch its operations in code order, using at most 21 ticks. Reserve
control slots even on panels which need no setup or return.

To price data service, give each input its own permutation **for
scheduling only**. Within a group of eight consecutive sectors, map
each input sector to its actual bank, relative to the destination.
Use identity order for output sectors and arithmetic. Number these
virtual sectors consecutively across the train. Pair them into
virtual tiles of two sectors, and take the tiles three at a time.
These triples can straddle calls. This changes no instruction, byte
source, dependency or result.

For triple g, start at 13 + 4g. Use the following relative ticks for
tiles i = 0, 1, 2. Low and high mean the even and odd virtual sectors.

| Work | Tick |
|---|---|
| Both left loads | i |
| Right low load | (i + 2) mod 3 |
| Right high load | 3 |
| Both logical operations, pipes 2 and 3 | 13 + (i + 1) mod 3 |
| Paired store, pipes 0 and 1 | 16 + (i + 1) mod 3 |

The arithmetic consumes the two **physical** inputs at the original
logical position. At a store tick the three concurrent reads avoid
both of its banks. The pattern of bank numbers repeats every four
triples. Hence a 16-tick motif suffices to check all service, even
when the inputs and output have different phases. The interval is
64 n / 3 cycles, including control. This is an existence statement
about a joint schedule, not an assertion that hardware finds it.

### Dense releases

Release each call on the tick of its MOVZ dispatch: at 0,
⌊64n/3⌋ and ⌊128n/3⌋ in each period of 64n. The calendar must finish
every call within ⌈64n/3⌉ + 32 ticks of its own release. This is a
bound on response at the optimal rate, not the isolated minimum.
An admissible response bound on every call is stronger than
periodic feasibility: in the latter, a schedule could assign one
stage per period and keep an arbitrarily deep pipeline full.

### Permuting a dense panel

The order and allocation of the witness are not restrictions on
competitors. For a second way to certify a witness, decode its linked
function. Require the same loop envelope, any permutation of the 128
named data beats and the correct output expressions. Require the
sequential shadow check, including the read-before-write condition,
for every alias permitted by the function contract.

For each panel reserve a full strip including the entry and return
even when not executed. Pitch 30. Width 5 for loads, 8 for branches
and returns, 3 otherwise. The 135 tickets occupy 543 positions. Thus
dispatch needs at most 18 ticks per panel, with at most ten operations,
six loads and four branches in any one tick. Use the same starts
⌊64p/3⌋. Delay all execution by five ticks. The first data service
starts no earlier than tick 17, pointer updates and subtraction no
earlier than 19. The entry dispatches at zero. The longest allowed
dispatch-to-completion time on the constructed train is 58 ticks.
Retain the same releases and add five ticks to the response bound. Check the interval
under the same model without specializing competitors or ignoring
control flow. This construction need not minimize isolated latency.

### Emitting panels

A tile is an independent five-instruction sequence. At pair index
j, use LDP Q0,Q1 from A and LDP Q2,Q3 from B, both at byte offset
32j. Combine (Q0,Q2) and (Q1,Q3) into Q0 and Q1 respectively. STP
those two registers at offset 32j in D. A tile order must contain
every index 0 through 15 exactly once. Use that order in every panel,
with the same counted loop and return as the dense witness.

Require correctness and the permuted-panel timing result for every
order. Require distinct triples of operation, length and order to
give different machine code. Number orders from zero, inserting j
at the digit in radix j+1. Extract the digits in decreasing order
of radix by quotient and remainder, starting with radix 16. The order is an optimization parameter
for hardware measurements, not a parameter of the cost model.

### Interchangeable schedules

A reservation table assigns each resource and absolute tick an
integer allowance. A plan can occupy a table if its total demand in
every cell is at most that allowance. Compare totals, not individual
instructions: one implementation may split or merge reservations.
Concatenation adds tables; delaying a table translates its cells.
Domination must survive folding modulo the period, including when
multiple absolute ticks land on the same phase.

Tile a line with a sequence of tables. Give each request a positive
integer length in tiles and the next consecutive group of that many
tables. A placement that fits its group can replace any other placement
for that group without consulting the rest of the sequence. Require
a legal placement and completion in the request's own window in addition
to these capacity checks. If the tables repeat up to translation after
Q tiles and fit folded into P ticks for one such group, any prefix of
at most kQ tiles fits folded into kP ticks (k positive), and therefore
also without folding. This rule works for unequal lengths. It neither
creates dependencies across requests nor discharges any.

### Dispatch by address

A second entry point for dense masks can choose among four entire
counted loops at run time. All must implement the same operation and
size under the same contract. Test bit 6 of X0 XOR X1 (high digit)
and X0 XOR X2 (low digit). The index j in 0 through 3 selects a
landing at byte 68 + 384j. Count offsets from the function entry.
Check the actual control transfers, both NOPs at the landing and
the 348 bytes starting eight bytes later. Require 1,576 bytes in
the function. Unexecuted padding has no effect.

Every path contributes two scalar EORs into X3 and X4, a test branch
on each result in order, a direct branch, then two NOPs. Use one
integer beat per EOR and per NOP, one choice beat per branch. Both
test branches depend on the corresponding EOR. Predict control as
for the loop; there are no other dependencies from these seven beats.
The first loop instruction redefines X3. Use the dynamic order, with
one dispatch chain spanning the join. This is a specialization of
weave-v1. Apply the same observation and competitor rules to the
whole function, without requiring anyone else to use a selector.

Schedule all seven dispatches at release, the four integer issues
then and all three branches three ticks later. Move the permuted-panel
placement one tick later, including execution. This gives a response
limit of ⌈64n/3⌉ + 38 and maximum dispatch-to-completion time 58.
Require the same minimum interval 64n/3. Reserve an entire header,
the full dispatch slice and all controls at **each** panel, including
interior ones. The service slots of a panel must be interchangeable
under any supported order and placement. Hence even independent calls
of differing sizes, functions and address triples can use consecutive
panel groups. Release at ⌊64p/3⌋ for a call starting on panel p.
Also score a finite batch from empty to last completion. Pool the
reservations on one absolute time line, without wrapping. Give each
invocation its own behavior, trace, jobs and placement; no fusion or
sharing of information between the independent problems. For any
nonempty list totaling M panels the dispatched functions must finish
in ⌈64M/3⌉ + 38 ticks, regardless of order, sizes, operations, input
data or layout. Select one hard path for each competing behavior
before scheduling. Every schedule for the resulting batch must take
at least ⌈64M/3⌉ + 3 ticks. Even the shortest load occupies four
ticks. This gives a uniform additive gap, not an exact finite
makespan. These are independent scheduling instances, not a chain
through the caller, aliased memory or a predictor.

### Address selection experiment

Freeze the four 8,192-byte selectors, their linked callers and
comparisons in `evidence/hot` before three fresh single-vCPU
c9g.medium launches. Use the dense caller protocol below: 512 warm
calls, 27 shuffled batches of 16,384 calls, medians per launch in
user cycles and elapsed ns. Count the selector and both landing
instructions inside the invocation. No leading or trailing correction.
All methods in one comparison get the same caller apart from the BL
displacement. Require exact function bytes, caller templates, one
direct call to the stated symbol, and the same counter checks.

Use all four relative line phases with destination offset 0 and
source offsets 0 or 64. For all four operations compare:

* The selected function and a control that skips the two NOPs at
  each landing without moving any loop. In each direct B add 2 to
  the forward displacement in words.
* Each 348-byte arm alone at a 64-byte-aligned entry. Use all
  four at every phase, including the three not selected.
* The five compiler controls from the dense experiment plus
  `columns`, a C vector loop with the same column order as arm 0.

Score the sixteen selector medians against 1024/3 cycles per call
on every launch, missing at factors over 1.2 in either direction.
This tests the direct interval forecast; we expect misses. Separately
require at least 10% higher throughput than plain C and 5% higher
than the fastest of all six C medians, **both** cycles and ns in
each cell. Test whether the selector pays for itself across the four
phases: for each operation and launch, sum gross cycle medians under
equal weights. Compare with the smallest of the four sums for a
fixed arm. Predict a lower sum, not that selecting is always faster
than knowing the phase in advance.

Report held layouts separately. For XOR, reverse bit 6 on all
three pointers, then test four more tuples with offsets not all
divisible by 64. For every operation also change the phase between
calls: initialize a 64-bit word to 1 for each batch, XOR bits 6,7,8
into bit 6 of D,A,B respectively, then apply the three XOR shifts
left 13, right 7 and left 17, in sequence. Include that address
generation for every method. A batch may overwrite old outputs;
only a single invocation has a replacement contract. Neither
identical-address hot repetitions nor this changing-address
diagnostic measures a schedule of independent jobs from empty.

### Dense caller experiment

Freeze the assembled 8,192-byte specialization, five compiler
controls per operation and the eight placements in
`evidence/dense/cohort.json` before three fresh c9g.medium launches.
Use one pinned thread. Run every case in every one of 27 shuffled
rounds. Verify canaries and results before timing, including exact
aliases and overlapping inputs on the witness. All timing inputs are
disjoint. Count user cycles and instructions together, enabled time
equal to running time. Reject a launch with a wrong case, missing
sample, overlapping measurement, nonpositive reading or an instruction
count off by more than 500 per batch. Do not trim outliers.

For each hot case take the median of the 27 batches, separately per
launch, then divide by 16,384 calls. Each batch follows 512 warm calls
on the same arrays. Include the direct caller, loop and measurement
overhead; subtract nothing. Also report elapsed ns per call. Compare
the witness to the byte loop (`plain`), the word loop (`words`) and
the fastest median among all five controls, on the same operation,
placement and launch. A speed ratio is control divided by witness.
Primary product test: page-aligned XOR must beat the byte loop by
at least 10% in throughput on each launch, in both cycles and ns.
Stronger test: at least 5% against the fastest of all controls for
each operation and every placement with line-contained store pairs
on every launch, in cycles. Score the other two placements,
`cross` and `shift`, separately: half their store pairs cross a
64-byte line. We expect larger gaps there.

For all 96 hot witness medians report gross cycles divided by
1,024/3. A median below one challenges the physical read floor.
The engineering target is ≤1.10 for page-aligned XOR. Separately
test the naive forecast that a processor realizes the model optimum
directly: a miss means the larger value exceeds 6/5 of the smaller;
one miss fails. We expect this forecast to fail. The caller, counter
boundary, repeated addresses and possible hardware stalls are outside
the independent callee theorem. This does not validate forecasts for
arbitrary code. The instruction order was selected in earlier
experiments on this CPU family. The launches, not the problem, are fresh.

Keep these diagnostics out of the score:

* XOR passes cycling through 16 or 8,192 triples of bitmaps
  (384 KiB or 192 MiB in aggregate).
* Timestamped trains of 128 short 128-call XOR batches per round.
  Report the fraction below 400 cycles per call. An exploratory
  oscillation straddled this threshold; it need not have two modes.
* Chained calls on the same destination, also supplied as the
  left operand, the right operand or both. Inputs evolve and may
  become constant. Do not run a restricted C control on aliases.

## Cuts through a word result

A reduction must get information **into one register**. Merely
counting bytes read before return does not express that requirement.
Separate the calendar of executed instructions from the information
that can reach the result through those instructions.

### Byte columns

A board has N rows and C columns. Each cell is a symbol from an
alphabet of size B. A puncture hides one row in each column. Call an
answer recovering if the public cells, the locations of the holes
and the answer determine the hidden cells, for every puncture. For
example, add the little-endian words modulo B^C. After subtracting
the visible contributions, the remainder has exactly one unknown
digit in each position. No two of the unknown digits can carry into
each other. Columnwise exclusive OR has the same property for binary
digits or groups of bits.

Suppose that on every board x one can exhibit a puncture and send a
notice in an alphabet of size A. For any board y with the same notice
and agreeing with x outside x's holes, the answer must agree. The
holes can depend on the input. For a recovering answer require

    B^C ≤ A N^C.

Indeed the holes, the notice and the remaining (N−1)C cells encode
all NC cells. This pays even for the choice of the holes. A narrow
channel may disclose an arbitrary function of the input. It would be
incorrect to argue that, on a single reference run, a one-bit signal
could not distinguish every one-cell change from that reference.

### Influence cones

Use a tree per principal result, with arbitrary fan-out by copying
subtrees. Values and intermediate precision are unrestricted. Leaves
name observation ports. Give each port a list of observed rows in
each column at the current input. An observation can be indirect; its
address and any forwarding decisions can depend on earlier observations.

* A constant costs no observations. A probe names one port and a
  list of steering ports. A change needs a changed observed cell on
  one of those ports.
* A join has two children. It can also consume a hint from an alphabet
  H, with an arbitrary list of supporting ports. A change requires a
  change in a child, or a different hint and a changed cell on its
  support. Support lists can include the entire ancestral observation
  set. Allow arbitrary gate functions.
* Account for the returned word and each control decision that can
  affect it. Record decisions in reverse order. Each can steer the
  continuation by an entire word, including indirect targets. A fixed
  continuation need not consume a word.

For any two executions on the hard family with different answers
and the same number of decisions, require a change as above for the
answer or for a pair of corresponding decisions. This is a local
disagreement certificate: a program following the same control path
must change the answer wire, and otherwise the first divergent decision
has the same computation up to that point. Subsequent trees need not
correspond. Use actual port observations on the first execution. Do not
require counterfactual paths to have the same schedule.

### Joint time law

For a given placement, use the issue time of the actual producer
for each observation. Require these additional constraints on that
same placement. A probe cannot arrive before its port, or less than
four ticks after any steering port. A join takes at least one tick
after both children and every hint support. The answer must be ready
by completion. Each material decision takes at least one tick after
its cone and resolves before the next material decision and the
return. Thus, counting backwards from completion D, the last decision
has its inputs by D−2, the one before that by D−3, and so on.
Check this even if several targets were predicted. An unconditional
return need not wait for the answer. Finish prices all work.

The trees impose minimum transmission times. They are not additional
uses of physical execution slots. A multicycle operation can spend its
ticks on a binary tree (e.g. four inputs in two ticks). Splitting it
does not erase its physical jobs. The time law grants perfect overlap
between the two descriptions subject to their common issue times,
decision times and completion. It does not model a finite issue window.

### The last three ticks

Cut at T = D−3. In each column charge two units per cell observed
before T, one at T, none later. Repeated observations can be charged
repeatedly. A shortfall below two per row guarantees a row where a
change cannot have arrived before T. To rule out a response from
that row by D, add the following charges:

* Follow the answer tree back three ticks. Follow the last decision
  back one and the preceding decision back zero. Older decisions
  needed their inputs before T.
* When following a probe whose port arrives at T, add one unit per
  observed row. If later, add two. Steering was complete before T.
  When following a join at depth zero, all inputs had to arrive
  before T. At a positive depth, retain its hint and follow both
  children with one less tick.

If each port arriving at T+k contributes at most 2^k additional
units, a tree due k ticks after T adds at most 2^k. This is the
binary fan-in budget with staggered arrivals. The three roots add
at most 8 + 2 + 1. Keep at most 7 + 1 hints, padding missing joins.
The notice consists of those hints and the number of decisions. A
puncture on rows still below two now satisfies the encoding test.
Neither the positions of the punctures nor a common order of probes
are given to the algorithm.

## AArch64 / Neoverse V3 / cone-v1

Start with the ports variant of issue-v1, including its ordered
dispatch stage. Price a whole scalar-returning function. In addition
to the instruction calendar, require the joint time law above.
A scalar probe has one result port per GPR, at issue + 4. A vector
probe has one port at issue + 8 on the scalar side (six ticks for
the load and two to cross domains). A GPR result can expose one
row per byte column; a Q result two. This allows unaligned reads:
eight consecutive bytes cover at most one of each residue modulo
eight. Signals in a pair are distinct ports of one issue event.
Charge four GPR result slots per tick at most. Give each join
eight hint values. A condition or carry can enter through the hint;
treat a full flag-producing computation as a principal input if
needed. Variable shifts, flag operations, multiply-adds, table
lookups, implicit traffic and reassembly of wider operations all
owe the same projection.

The competitor machine is every admitted behavior, not a list of
reduction instructions. It includes variable paths, private work,
arbitrary schedules and arbitrary steering of probes and code.
The scalar transmission delays, the hint width, and serialization of
material control are model laws. Projecting other machine code to these
laws, including any bypasses, memory forwarding, speculation and
vector-to-flag paths, is an unverified bridge.

### Word fold

| Rule | Obligation | Reason |
|---|---|---|
| Inputs | N consecutive little-endian 64-bit words; N = 8, 12 or 16, fixed at assembly time. | One to two cache lines. |
| Result | Sum modulo 2^64, or bitwise XOR of all N words. | Every digit can carry information. |
| Charge | Entry through return, empty start, worst-case isolated completion in cone-v1. | Measure the dependent use of one word. |

### Word fold on AAPCS64

| Rule | Obligation | Reason |
|---|---|---|
| Arguments | X0 points to 8N readable bytes, aligned to eight, without address wrap. No overread or public writes. X0 returns the result. | A slice of ordinary 64-bit counters. |
| Projection | Account for all executed instructions, observation ports and scalar influence cones on the fixed-address experiment. | Allow other algorithms and arbitrary scratch without free data or control. |

Use a board of N words by eight byte columns. Write N = 4m. Suppose
all inputs can finish by m+5. Then T=m+2 is 4, 5 or 6. Before T
there are at most 4(T−4) GPR results and at T another four. No Q
port can arrive on the scalar side before T+2. Thus the total charge
per column is at most 8(T−4)+4+11 = 2N−1. Encode the number of
decisions in four bits and the eight hints in 24 bits. Even with
four bits per hole position this is only 60 bits for a missing
64-bit word. Hence at least one input needs m+6 ticks.

### Streaming scalar clock: relay-v1

Refine cone-v1 with a causal delivery mechanism. Start with an empty
scoreboard and a hot sequential instruction stream; the first four
forms and producer references arrive on tick zero. Supply the next
four each tick until the final partial group or return. Permit a single leading test of a ready address bit, including
its dispatch, branch job and resolution before return; the hot
presentation stage can select the first group from the ready bit
at tick zero. No other jumps or internal return. For scalar loads,
binary operations and return, get forms and last-writer names in
program order. No later instructions, load values or hints are supplied.
All memory addresses in the witness are offsets of the ready base.

Use the same oldest-ready arbiter as queue-v1. In program order offer
each dispatch immediately followed by its execution request. Dispatch
depends on the preceding dispatch start. Issue requires its dispatch
and all producer finishes; use the ports profile, simple ALU first.
No packet jobs. Name the two requests for instruction i by 3i and
3i+1. Audit renumbering, supply, dependencies, transmission and final
completion as in cone-v1. The policy does not see the candidate
deadline. The oracle adversary still has the entire cone-v1 domain.

### Aligned pair selection

On entry branch on bit 3 of X0. Divide the input into groups of four
words. In each group issue two single loads and a pair. For an even
word address, load words 0 and 1 singly, then words 2 and 3 together.
For an odd address, load 3 and 0 singly, then 1 and 2 together. Thus
all pair addresses are multiples of 16. Reassociate the reduction to
feed each new group into live partial results. The variant consumes
more instructions than all pairs. Keep the same contract, including
the eight-byte alignment, for every competitor.

### Fold caller experiment

Test the scalar-returning functions on three fresh c9g.medium
instances. Use Linux user-mode cycles and instructions with no
multiplexing. Pin one thread. Take the median of 27 permuted rounds,
131,072 direct calls per cell after warmup. Keep call, return and
loop control; subtract nothing. Also take elapsed nanoseconds per
call. Verify each answer on zeroes, all ones and pseudorandom input,
then check the ring endpoint. Require the expected linked bodies,
call targets and dynamic instruction counts (tolerance 500 per batch).

Primary: the result in X0 is the *actual address* of the next record.
Use 32 hot records, stride 256 bytes, with a common displacement
0, 8, …, 56. Choose the last word of each record to close the ring.
No benchmark-specific mask, address calculation or load between calls.
A caller in which all arguments are ready is a different workload:
repeat one record there, restoring X0 before each call. A separate
dependent control varies the displacement inside the ring.

* On every primary cell forecast the complete selected call with
  relay-v1. Require the ratio of larger to smaller ≤ 1.20. Report
  separately the same test on the fixed even arm without the branch,
  the all-pair tree and Clang scalar. The vector control is timed but
  not decoded by this scalar checker. These are replication launches
  after selection, not unseen implementations.
* Against Clang 23.1.7 at -O3 -mcpu=neoverse-v3 require at least
  1.30× the rate, and at least 1.10× with both vectorizers disabled,
  in cycles and nanoseconds. Report independent and mixed results
  separately. No forecast of branch recovery or independent rate.

## A weighted converse for circuits with side channels

A read which arrives a tick later needs twice the room in a
binary reduction tree. Use the same byte-column experiment, but allow
an arbitrary information budget for the *variety* of control paths
instead of charging a particular number of cycles for resolving each
decision. Also allow the load machine to be strictly faster.

### Certificate for one column

Give the N rows nonnegative weights w. The weights may differ by
schedule, column and even input. For a tree with deadline D require:

1. If a port naming row i is available at t, w(i) ≤ 2^t.
2. For any tap ready at t, the sum of the weights of the rows it
   observes, including its steering support, is ≤ 2^t. Count a row
   only once inside the tap.

These conditions suffice to price the entire cone. The union of all
taps (including steering, excluding hint supports) costs at most 2^D.
A more useful inequality **also counts joins**. Draw a horizontal
cut with b ticks remaining from the root, b ≤ D. Let J(b) count the
joins in those top b levels. Put L = 2^(D−b). Then

    L (1+J(b)) + Σ over tapped rows i of max(w(i)−L, 0) ≤ 2^D.

At the cut one subtree costs L. Above it a leaf contributes L plus
the excess, which is at most the larger of L and the leaf's total.
Joining two children adds their bills exactly if repeated rows
remain billed; taking the union can only reduce it. At L = 1 the
first term is the number of leaves of the truncated full binary
tree. This is a weighted form of Kraft's inequality.

### The information in a tree

Assume total row weight in **each column** exceeds 2^D. Some
row is necessarily absent from the taps. Charging every possible
hint in the entire tree would give an exponentially large notice.
Instead reveal, in preorder, just the hints in the largest number r
of top levels containing at most max(N−2,0) joins. Stop at depth D.

If r = D, any still deeper hint cannot speak: its join would have
needed an input before tick zero. Otherwise put b = r+1. Then
1+J(b) ≥ N. In each column some row of weight **greater** than L
must still be absent from the taps: otherwise the excess inequality
would give total weight ≤ 2^D. All hint supports below the revealed
levels arrive by D−b and so weigh at most L. Hence in every column
there is a hole untouched by both the taps and the omitted supports.
This proof works even when the binary tree has many copies of an
intermediate value. Choose the holes by the uncovered positions,
not by the numerical weights in the proof.

### What a path must identify

Give the sender a free label from P possibilities on each input.
This charges variety, not the number of dynamic branches. Within a
label require the same steering footprint for the taps of the answer.
Agreement on its cells must then imply:

* the same answer tree with hint values erased, and the same set
  of rows observed by taps and omitted supports at the cut;
* if answers differ, a disagreement on the answer tree.

For the cut use the candidate deadline, not the program's actual
completion time. A path can use an arbitrary label, for example
the sequence of conditional and indirect targets. It need not
identify the input or the contents of any dynamic address calculation.
Only observations feeding the answer matter. Even a different
schedule for every input is allowed.

No bits for the holes need be sent. In each column choose a fixed
spare outside the common steering footprint. Copy its public digit
into the hole and suppress the spare. On equal labels this retains
all steering digits in known positions, hence determines the same
observed sets and the same holes. Put the displaced digits back.
Equality of transmitted hints then forces equal answers. For a
recovering answer, the two boards must coincide. Counting gives,
for B-ary digits, C columns and H-ary hints,

    B^C ≤ P H^max(N−2,0).

Consequently a violation of this inequality forces **some** run
to exceed the proposed deadline. The weights, spares and holes
are proof devices, not parts of the program or timing model.

## AArch64 / Neoverse V3 / variety-v1

Use the same physical jobs, joint transmission check and completion
boundary as cone-v1, but allow any of the three issue-v1 load
profiles. For rivals require the label and agreement law above instead
of the disagreement law using all decision wires. On the fixed entry
experiment this allows a different answer computation on each label.
Charge the transmitted word for the actual execution. Permit arbitrary
private work and indirect addressing. Keep all three hint bits. An
upper bound must use a concrete execution with a valid schedule.

At most ρ GPR words arrive in a tick: 4 under ports, 5 under pairs
(three loads of which two may be pairs), 6 under open. Give each row
weight 16 if seen by tick 4, else 32 if seen by 5, else 64 if
seen by 6, else 80. For N ≤ 16 the total per column is at least

    16 [N + max(0,N−ρ) + 2 max(0,N−2ρ) + max(0,N−3ρ)].

Why 80? A vector probe at tick 8 has budget 256. Steering can use
six earlier rows of weight 16, leaving 160 for its own two rows.
At 9 the steering budget is at most six rows each of weights 16
and 32. At 10 even pricing the first two waves at 32 and the third
at 64 fits. At 11 the entire column fits. A steering observation
arriving by tick 3 is impossible. This prices mixed scalar and
vector code without assuming they use the same binary operations.

For each word fold allow the largest integral P with
P·8^max(N−2,0) < 2^64. At N = 16 at most fourteen three-bit hints
are needed. If an accounted faster implementation exists at that
length, its trajectories require **at least 2^22**
labels under this law. The law is a separate projection assumption;
a branch with many indirect targets need not satisfy the cap.

## Streaming reduction

For associative, commutative binary reductions, an ordered stream of
ready values is sufficient. Each tick bring in the arrivals, then
combine as many disjoint pairs as the current capacity permits. Each
pair becomes one value in the following tick. Carry an odd one
forward. No advance knowledge of the stream or future capacity is
needed. With q ready values after arrivals and g gates available, the
smallest next stock is max(⌈q/2⌉, q−g). This is monotone in q: the
greedy policy never has more work left than any other legal one.

With unlimited gates, let x(t) be the number of arrivals at tick t.
A single output can be ready by D exactly when no arrival is later
than D and the nonempty input satisfies Σ x(t)·2^t ≤ 2^D. Compare
the entire gate forest with the same inequality as in the lower
bound. Sufficiency here concerns unit-time gates; instructions still
have to meet the full machine constraints.

### Generated word folds

| Rule | Obligation | Reason |
|---|---|---|
| Inputs | N contiguous little-endian 64-bit words, one fixed N from 1 through 16. | Specialize the whole call. |
| Result | Sum modulo 2^64 or XOR. | Each byte affects the answer. |
| Charge | Entry through return on one fixed variety-v1 profile, with corresponding four-wide policy for the witness. | Test the family across machine widths. |

### Generated word folds on AAPCS64

| Rule | Obligation | Reason |
|---|---|---|
| Arguments | X0 points at 8N readable bytes, aligned to eight without wrap. Return in X0. | A slice of ordinary 64-bit words. |
| Projection | Exhibit an Anvil execution preserving the returned word and accounting for the instructions and their dependencies. | Include adaptive competitors beyond the witness decoder. |

Load up to ρ consecutive words each tick starting at zero. Form
as many pairs as possible *within* a wave. Collect each wave four
ticks later. Combine available pairs in queue order, reusing the
first operand's register except at the root. Return the root in X0.
The actual lower and upper prices coincide with the smallest D
satisfying

    16 Σ_{0≤i<N} 2^⌊i/ρ⌋ ≤ 2^D.

For the upper bound replay every binary under the causal controller,
including dispatch, dependencies, issue conflicts, X0 and return.
For exclusion the steering-safe weights are sometimes smaller than
the terms of this sum, but still exceed 2^(D−1). At 13 words under
ports, capping all weights at 64 instead of 80 would lose that result.
No assertion about lengths beyond 16 follows from this finite check.

### Cascade clock discrimination

Link the 96 generated entry-through-return symbols and time each
directly with the dependent fold caller, same records, counters and
27 rounds. Keep every offset 0, 8, …, 56. Use three fresh launches.
Forecast every body under **every** policy, even when its profile
differs from the one used to generate it. Score the worst factor
against 1.20×, and mean absolute cycle error. Also separate the
16-byte-aligned cells and count cases by whether an actual load
straddles a 64-byte line. Count each linked placement, including
identical bodies at different addresses.

These are new combinations and placements, not a claim of 96
independent algorithms. Hardware may discriminate timings without
identifying any one of the modeled limits.

## Execution without an observation ledger: spur-v1

Separate two questions. What resources suffice to execute the linked
function? What information can any program using those resources
return by the same deadline? Grant the rival unbounded register values
on the fixed input experiment. It supplies executable formulas, not
an agreement law or an accounting certificate.

A program is a decision tree. Each fork computes an expression and
selects a child by an arbitrary function of its value. Each leaf
computes the answer expression. Intermediate values can have arbitrary
precision. Unroll loops and substitute definitions for registers;
sharing a computed value need not cost anything extra. On a finite
input family a terminating deterministic program needs only a finite
unrolling, not a prescribed size bound.

Expressions have three instructions:

* Take a constant.
* Read. Use any two expressions to select a list of rows in **each**
  byte column. Take any function of those values and the
  bytes read. Every read names a reply. All uses of a reply on this
  execution must name its actual rows. Copies can share it freely.
* Join. Apply any function to two expressions and a hint computed by
  applying any function into an alphabet of H values to a third
  expression. This includes consuming all four condition flags at
  H = 16. The hint provider can itself use hints.

On each input choose any legal issue-v1 back-end placement, even
without a front end, and any table of replies fitting those jobs.
Each slot of a scalar pair holds one row per column; a vector reply
holds two. Use the same reply delays as variety-v1. Read results
wait for their reply and until at least four ticks after both selecting
expressions are ready. Constants are ready at zero. A join costs one
tick after its three operands. Unlimited gates, free copying and
perfect path prediction. Resolve the decisions along the path in
order, each taking one tick after its input and the previous decision.
Return takes one tick after the decisions. Finish all work, including
the answer, by the deadline. These rules are a relaxation, not
additional reservations on the witness's calendar.

### The cylinder argument

Cut each answer tree at its speaking radius as for variety-v1. Protect
the observed cells of every tap together with **all** reads computing
its address, recursively. Include all observations supporting hints
below the cut. They miss a row per column by the same weight inequality.

Two inputs choosing the same path may protect different sets. If they
agree where both are protected, those sets must actually be equal.
Induct up the expression: before comparing two reads, apply the same
test to the expressions selecting them. Those see only protected
cells, so they choose the same rows. If the transmitted hints agree
too, the answers agree. This handles arbitrary chains of indirect
reads, including addresses computed inside unrevealed hint providers.

Choose one missing row per column by a fixed rule on the protected set.
Stuff an *extra* arbitrary digit in each of those positions. Send the
stuffed board and the path and hint messages. Equal transmissions imply
agreement on the intersection of the protected sets: neither board was
changed there. Hence equal sets, equal holes and equal answers. Recovery
gives both original boards and then the extra digits. This injection
proves B^C ≤ P H^max(N−2,0) **without** a common steering footprint,
a decoder for the reads, or a channel for the hole positions.

A fork whose expression uses no reads cannot vary with the input.
Every other fork needs its input no earlier than tick four. At deadline D
therefore at most max(D−5,0) such forks fit before return. For fan-out
F, a padded string of their outcomes has at most F^max(D−5,0) values:
until the first differing choice the same program consumes each symbol.
This derives the label budget instead of imposing it on the program.

### Register machine: anvil-v1

Remove serial branch resolution altogether. Take a finite program with
arbitrarily many registers, initially constant. Inputs reach the machine
only through loads. Interpret the following shapes directly:

* A load uses two address operands. Each reply sees rows as in spur-v1,
  selected by both operands. Write one or two registers. Use single,
  pair or wide. This admits register offsets and unaligned windows.
* Arithmetic takes any two registers and any H-valued function of
  a third. One result can carry a tuple, e.g. a value and flags.
  A scalar operation takes one tick; a vector operation takes two.
* A branch chooses among F continuations by any function of one register.
* Return any register. Copies and fixed private slots can be represented
  by renaming registers, including preserving old versions.

Issue these jobs on one issue-v1 back-end calendar. Require each to
have its true operands at issue. Record readiness at the scalar
interface: vector producers add two ticks; vector arithmetic consumers
may use operands two ticks earlier, representing the vector side of
the interface. Load addresses and branch conditions are scalar.
Resolve branches concurrently. Grant perfect path prediction. The
returned value must be ready by completion; return itself may issue
early. The placement may depend on the input. This prices completion
of **all** jobs. A dependent caller can sometimes use a result before
all branches resolve. The two boundaries need not coincide.

This is a shape language, not a complete ISA. It grants arbitrary
operations at those arities. A true three-principal-input operation
needs a separate justification, such as a two-tick decomposition.
Dynamic aliasing stores, a fused two-register compare-branch and
three-input operations with no two-source decomposition at the
specified latency are outside this interpreter.

The interpreter emits the exact operand lists and selected rows.
Substitute the current register definitions for each source as the
program executes. A live register always equals its substituted
expression, all reads in that expression are paid by the executed
loads, and its expression is ready by the register's own availability
stamp. Every fork whose test contains a read needs a branch job at tick
four or later. At most three issue per tick. Thus the same injection
applies with **no serial ordering** and P = F^(3 max(D−4,0)).

### Word folds against executable rivals

Take any of the three issue profiles and the same 1…16 word tasks.
On the fixed entry experiment translate the accepted loads and joins
to anvil-v1. Supply X0 as both address arguments; the offset selects
the row. Pack each reply as a little-endian word. Use both destination
names equal on a single load (the first wins), and the low and high
names on a pair. Feed a constant hint to each join and return X0.
A leading alignment test on a fixed argument has a constant outcome.
Keep its branch job. Use the same back-end slots as the causal policy,
including return.

Every deadline one tick below the certified optimum is at most nine.
Three separate relaxations still exclude it:

| Rival | Outcomes per branch | Hints per gate | Maximum notice space |
|---|---:|---:|---:|
| anvil-v1, parallel branches | 2 | 8 | 2^15 · 8^14 |
| spur-v1, ordered branches | 3 | 16 | 3^4 · 16^14 |
| spur-v1, ordered branches | 45 | 8 | 45^4 · 8^14 |

Each space has fewer than 2^64 messages. Anvil is also an attained
minimum in its own right. These rivals have no assumed label budget,
no fixed-address rule and no given sensitivity ledger. Relating an
instruction outside the checked slice to one of these shapes remains
a separate obligation.

## The price of not knowing the machine

Two machines can have optimal schedules for the same computation,
yet have **no program** optimal on both. On one input a program
executes the same operations on both machines. Permit completely
different placements. Do not give the program a machine identifier,
elapsed time or different initial state.

### Simultaneous deadlines

| Rule | Obligation | Reason |
|---|---|---|
| Inputs | 16 contiguous little-endian 64-bit words. | Fixed size, no length argument. |
| Result | Sum modulo 2^64 or XOR. | Each byte affects the answer. |
| Charge | Return and job completion from an empty scoreboard on ports and triad-v1; separate deadlines for first use. | A single instruction path must work on both. |

### Simultaneous deadlines on AAPCS64

| Rule | Obligation | Reason |
|---|---|---|
| Arguments | X0 points at 128 readable bytes, aligned to eight without wrap. Return in X0. | Allow either word parity. |
| Projection | Same Anvil program and initial file at both capacities. Apply the front and speculation rules of the chosen experiment. | No machine identity is supplied to the program. |

Use the anvil-v1 competitor machine. Compare the ports profile
(four result slots) to **triad-v1**, the same back end with only
three result slots. Each single or vector load claims one and each
scalar pair two. This is a sensitivity experiment, not a claim
that the chip physically has three slots.

For one machine with reply times u and another with reply times v,
align deadlines D and D+δ. Give a reply effective time max(u+δ,v).
An expression ready on both is ready by the later deadline at these
effective times. Each recurrence uses only maxima and positive lags;
the two address operands, full hint provider and repeated reads all
satisfy the same law. Neither placement has to realize a calendar
with those effective times. Count branch tickets on just one clock.

### Charging a particular program

Kraft's inequality with excess needs only a local certificate.
For every actual tap, charge the union of its rows with those of
both selectors, including all their dependencies. Require this sum
to fit 2^t by tap arrival t. At a join require both children priced
at least a tick earlier; every row supporting its hint must also
weigh at most 2^(t−1). There is no obligation to subsidize unused
steering sets. The speaking-radius and cylinder arguments still apply.

Here is a reusable sufficient rule. Let B be the earliest reply.
Price each port alone at most 2^t by time t. Also cap its bill
in units of 2^B at 14 by time B+4, 26 by B+5 and 32 always.
Price the whole column at most 256 such units. Through B+3 a tap
cannot use data to steer it. In the first four waves, the **whole
support** of an expression ready at B+j costs at most 3^j units:
a gate can have two children and one hint provider. Thus at B+4 a
tap can add at most two units of steering, at B+5 six, at B+6
eighteen, and at B+7 fifty-four. From B+8 onward even the whole
column fits. All these budgets concern one column at a time.

### A common hard input

Fix a program and a path budget. If the cylinder count is strict,
**one input** resists every deficit certificate, even at different
deadlines. A deficit means the execution fits the path budget and
admits local prices with column totals strictly exceeding the
root budget. If every input had such a certificate, pick one per
input and take the largest of the selected deadlines (a finite
domain). Delay each earlier certificate by r to match that deadline,
multiplying every price by 2^r. All local inequalities, as well as
the strict deficit, survive. The cylinder injection now contradicts
the count at a single deadline. No bits identifying the clock,
deadline or case are needed.

### One three-slot deadline

For sixteen words price a row 16 if seen by tick four, 32 by
five, 64 by six and 112 otherwise. At most three rows per tick
in these first waves. Hence total at least

    3·16 + 3·32 + 3·64 + 7·112 = 1,120 > 2^10.

A vector reply arrives at eight or later, with two rows at most
(224 = 14·16). This is the preceding rule with B = 4. No correct
anvil-v1 program always finishes in ten ticks on triad-v1.

### A joint deficit at sixteen words

Try D = 10 on ports and D+1 = 11 on triad-v1. B = 5.
In each column assign base weights 32, 64, 128, 256 by first
observation at ports tick 4, 5, 6 or later. Let q count vector
loads issued at ports tick zero. Each steals one result slot in
all three cumulative counts. Base weight is at least

    4·(32 + 64 + 128 + 256) + (256−32)q = 1,920 + 224q.

* q positive: discount each row in those vector loads by up to
  32, capping it at 224. Lose at most 64q in total. Any vector
  reply at effective time nine must be among these. Its two rows
  cost at most 448 together.
* q zero: by effective tick eight only scalar results are possible.
  On the three-slot clock five issue ticks supply at most fifteen
  such results. Choose **one** still absent row and increase its
  weight by 192. A scalar reply costs at most 448; a vector reply
  cannot arrive before effective tick ten. Even then two rows cost
  at most 448 + 256 (a duplicated row counts once).

Both meet the steering rule. In the first case the total is at
least 2,080, in the second at least 2,112. Both exceed 2^11.
Eighteen binary outcomes and fourteen three-bit hints encode only
sixty bits. The common-input theorem makes the alternatives simultaneous:
for each correct program **one input** resists nine ticks on ports,
ten on triad-v1, and the pair (10,11). Separate worst cases are not
being added.

### Two reduction trees

Compare time pairs in the order (ports, triad-v1). The two complete
AAPCS64 entry points per operation have the **same loads in the same
order**, four groups of a single, a pair and a single. Use the same
TBNZ to select 16-byte-aligned pairs, 15 operations and RET. Keep
the incoming X0 register available until the final combine. Only the
reduction orders change. Replay both clocks using the four-wide relay
policy with the corresponding number of result slots. Charge every
reservation, including dispatch. Transfer both ledgers to the same
anvil-v1 execution as above.

Rake is designed for (10,12), Brace for (11,11), in ticks. In the
register machine **a pair of upper bounds is attainable if and only
if it is at least (10,12) or at least (11,11) coordinatewise**. No other point is needed.
Relative to the individual minima, the best possible maximum additive
loss is one tick. For worst *ratio* Rake wins: 12/11 < 11/10. For
worst *absolute time* Brace wins: 11 < 12. A user who knows which
machine will run can choose the appropriate single-machine optimum.

### Hedge measurement

Link Rake and Brace with identical caller shapes. Compare both to the
word-fold selector, Clang 23, scalar Clang and the all-pair tree. Use
the Fold caller experiment unchanged. For each of three fresh launches
measure both word operations at all eight offsets. The primary outcome
is the direction of the Rake–Brace comparison on **dependent** calls.
Ports predicts Rake wins in all 48 cases, triad-v1 predicts Brace.
Require both median cycles and elapsed nanoseconds to agree strictly
on the winner. Separately score both clocks against the 1.20× target
across both candidates on all 48 cases. Report the controls including
independent calls, but do not price those as latency. The candidate
trees were selected using pilot data, not new algorithms.

## Fused shapes and speculative use

Keep the completion clocks, arrival rates and all old faces of the
frontier. Extend the rival language by arity. The register machine
**anvil-v2** includes anvil-v1 as the case with coincident comparison
operands and no compound jobs. Likewise spur-v2 extends spur-v1.

* A branch can test an arbitrary function of **two** registers in
  the branch job itself. No preceding compare job is required.
* The hint in a gate can be an arbitrary function of **two** further
  operands. This grants a fused comparison feeding a select.
* In one two-tick vector job, combine four inputs as two arbitrary
  binary functions followed by another. This includes three-input
  bitwise operations by repeating an operand. Use the existing
  two-tick vector-to-scalar delay. No third principal operand is
  granted to a one-tick arithmetic job.

For a hint involving two expressions the support growth bound in
the first waves is 4^j instead of 3^j. Strengthen the margin rule:
by B+5 cap one reply at 24 units, and cap the total at 128 units.
At B+4, B+5, B+6 the maximum steering bills are 2, 8, 32.
At B+7 the entire column fits. In the joint argument add the
192-point bonus only if the base total does not already
exceed 2,048; thus even the largest column costs at most 4,096.
All completion exclusions and the attained frontier hold for the
expanded machine. The costs of the original programs do not change.

### First use: flight-v1

When can a dependent caller consume X0, assuming even unresolved
branches were predicted correctly? Keep every back-end job, including
return, on one finite legal calendar. Impose **no completion deadline**
on that calendar. As before, the final result must be ready by D.
Branch resolution may be arbitrarily late; nothing waits for it.

Instead charge control delivery. Let w be the number of branch targets
the front end can supply per tick. Deliver them in program order,
including the return target. The j-th target (counting from zero) is
available at tick ⌊j/w⌋. Each job may issue no earlier than delivery
through itself. Deliver the whole path through return by tick D
(inclusive). Other instruction delivery is free. No limit on transient
registers, retirement window or code size.

If D ≤ 10 then **at most 11w−1 binary choices** precede return.
Thus the same proof works whenever

    2^(11w−1) · H^14 < 2^64.

The joint deficit uses only the shorter of the two deadlines for this
count. Neither the timing nor outcomes of outstanding branches need to
be transmitted. The same frontier is attained at every w ≥ 2 and
positive H satisfying this inequality. For example:

| Targets/tick w | Hint values H |
|---:|---:|
| 2 | 8 |
| 3 | 4 |
| 4 | 2 |
| 5 | 1 |

Both arms still execute the original body: two controls at most,
constant hint, same legal completion schedule. A three-bit hint on
the two-target front therefore costs no more than before. These are
sufficient conditions for the proof; violating one does not imply a
faster program. Without any bound on prediction, a decision tree
could branch on every input bit and return a different initial constant
at each leaf. Treating all those control decisions as free at first
use would destroy the question.

The same four front ends suffice for every generated and every
alignment-selected word fold. For deadline D below its optimum
(D ≤ 9, N ≤ 16), substitute (D+1)w−1 and max(N−2,0) for the two
exponents. Return still counts, even when the body has no branch.
Flight gives a minimum against its own optimistic calendars. The
causal upper bound uses a stronger, finishing policy.

### Sharing the front: passage-v1

Remove the separate bound on predicted targets. Supply **four whole
instructions per tick**, in order, from tick zero through D. Each job
may issue as soon as delivered and its operands are ready. Return
must be delivered, not resolved. Keep the arbitrary back-end finish
time of flight-v1. Allow the full eight hint values, binary branches
and all anvil-v2 shapes.

Branches and hint providers consume the *same* slots. On a path let
b count all decisions and g count all jobs with a possibly varying
hint. If C columns of N digits determine an answer with the
one-erasure recovery property per column, every input must see
every digit. Each job shows at most two per column. Including RET:

    b + g + ⌈N/2⌉ + 1 ≤ 4(D+1).

On each path, transmit whichever is shorter:

* one hint for every executed gate that can have a varying hint, or
* the speaking hints of the unrolled answer expression (at most
  max(N−2,0) entries).

Repeated uses of a register cost only one hint in the first method.
Those hints fix the whole annotated tree: a tap records dependencies
but not the data, a compound operation has only fixed annotations.
Prefix the message by the actual branch outcomes. The code tells the
receiver when the last branch was reached and how many gates occurred.
The choice of format, the length and the end marker cost no bits.
For fan-out F and H hints, **a single common budget** upper-bounding

    F^b H^min(g, max(N−2,0))

on every path suffices. Neither b nor g has to attain its individual
maximum on the same path as the other.

For sixteen words and D ≤ 10 this is 44 instructions. Even with eight
loads left for the data and one for return, b+g ≤ 35. The message
uses at most b + 3·min(g,14) ≤ 35 + 28 = 63 bits. The contradiction
needs 64. Use the shorter deadline in a pair of placements. This
argument applies both to individual deficits and to simultaneous ones.

### How much can a prediction buy?

In a stronger game, supply any number of instructions before the first
tick. Predict every branch correctly. All jobs must still fit on their
respective back ends and the result has to be available in time.
Call an input a hit if it beats **any** of the three barriers: nine or
fewer ticks on ports, ten or fewer on triad, or at most (10,11) on both.
Take their **union**, not three separate experiments.

For any fixed program correct on the counted inputs, and any collection
of K paths, at most K/2^22 of all 2^1024 possible inputs are hits
following those paths. It suffices to distinguish the K resulting
answer *expressions*, even if more paths reach them. No hypothesis on
dispatch width, how guesses are obtained, or when the collection was
chosen. This is a counting statement; a real input distribution need
not be uniform. In particular it implies no protection for a benchmark
that repeatedly traverses a short ring.

The stuffing argument works on any indexed subset of distinct inputs.
For P possible messages and U counted boards, it gives

    U · B^C ≤ P · (B^N)^C.

Use the path index and 14 three-bit hints for P = K·2^42. Align the
three different obstruction certificates at the same horizon before
sending a message. One pays neither for the chosen clock nor for the
locations of the missing digits. With an end-to-end correct program
and the four-wide delivery rule, charge the variable-length message
instead: even an arbitrary union of hit paths occupies at most half
the board space. Equivalently at least half the inputs individually
resist all three attacks.

### Removing the delivery assumption: herald-v1

Give competitors unlimited instruction and branch-target delivery.
Retain the oracle back end, with no deadline for unrelated work.
Instead restrict the *information* that can steer control on a fresh
input. The front end must commit to the correct answer expression
by the deadline. Other jobs need not be predicted. Selecting even a
deep expression is instantaneous and entails no redirect penalty.
The expression describes the computation, not its value, and may
include data-dependent addressing and fused hints as before.

Give this front end an arbitrary A-bit string about the record on
entry, then R bits per tick from tick five through the deadline.
Its output must be a deterministic function of that history, fixed
across inputs. It may remember everything; the messages can be
arbitrary functions of the entire input. No information from timing,
failed predictions, the caller or other channels is free.
Three bits per tick is motivated by a machine resolving three binary
branches per tick after first data at four. Treating three bits as the
*entire* feedback, including which outcomes are available when, is an
assumption. No such physical bound is inferred from resolution rate.

At D the front end distinguishes at most 2^(A + R·max(D−4,0))
expressions. Hence, even at unlimited width, the two-clock frontier
is unchanged whenever

    A + 6R + 14·log₂(H) < 64.

Use the shorter schedule in the joint obstruction. Each clock may
have its own front end. In particular H=8, R=3 admits **three**
bits of foreknowledge. With H=2 it admits 31. The witnesses use
no record-dependent control on each fixed entry family, so their
completion schedules work even with zero feedback and no advice.
The bound concerns a single program and protocols fixed before
varying the record. Picking a different protocol on every input
would be perfect prediction again.

### A clock that rewards guessing: aperture-v1

Vary only the instruction width W of passage-v1. There is still **no
separate target-delivery cap**. This is a diagnostic of the oracle,
not a forecast of physical branch throughput. On either back end, at
every W ≥ 7 the exact first-use minimum for the sixteen-word answer
is ⌊72/W⌋, including zero at W ≥ 73. This includes W=10 as an
experiment in removing the control cap, not a claim that the chip
can present ten branch targets per tick.

*Upper.* Chain eight wide probes, carrying all digits accumulated so
far in an address operand. Probes can compute arbitrary functions
of those operands and the reply. Execute 64 binary tests of the exact
answer and select a different initially constant register to return
at each leaf. This is a finite program with 2^64 leaves in the
rival language. All 73 jobs are charged, none escapes a resource
limit. But only delivery and the selected constant matter to first
use. The back end can run the probes and tests long afterwards.

*Lower.* A faster program would deliver at most 72 instructions
through return and make the value available by tick eight. At this
horizon even the complete expression including hint providers has
a missing row in every column:

* By tick six all reads are covered by the first three scalar waves,
  at most twelve rows per column. By tick seven any expression either
  uses only that set, or is itself one scalar tap with no steering
  observations.
* At tick eight a gate has at most four such operands. If any uses
  the early set there are at most three other rows, otherwise at
  most four rows total. A tap sees at most two rows plus one per
  address operand, since those operands are ready by four.

This settles the lower bound for W ≥ 8: the path alone must
transmit 64 bits. Mandatory reads
and return leave only 63 decisions. This bound uses no estimate of
prediction accuracy.

### A sharper cut: pricing an entire reply once

To reduce a message, charge each *tap*, not each returned row,
for one place at a cut. Use k as the largest depth through four
with at most three binary joins. Thus k is two, three or four.
Let s = D−k−1. Reserve λ ≤ 2^s per place. Give rows nonnegative
weights, zero on every reply by s. At a tap ready at t, s ≤ t ≤ D,
require λ plus the bill for its entire support to fit 2^t. At the
cut the remaining support is free. Adding over the binary expression
gives, with J counting joins through depth k+1,

    λ(J+1) + bill(protected rows after k layers) ≤ 2^D.

The same charge buys one place for a wide tap as for a narrow one.
A gate's hint is either sent or only sees replies through s. If k is
less than four then J ≥ 4. These are sufficient prices for sixteen
words. M_t denotes the indicator of a row not among scalar replies
through tick t in the given column. The wide discount caps each row
among wide probes issued at zero on triad; there are at most 2q
such rows if q early wide probes issue.

| Clock and attempted D | k | λ | Row price | Wide cap |
|---|---:|---:|---|---:|
| ports 9 | 2 | 64 | 64 M₆ | — |
| ports 9 | 3 or 4 | 0 | 64 M₅ + 48 M₆ | — |
| triad 10 | 2 | 128 | 128 M₇ | 64 |
| triad 10 | 3 | 64 | 64 M₆ + 128 M₇ | 96 |
| triad 10 | 4 | 0 | 64 M₅ + 64 M₆ | — |

The total plus the reserved places exceeds 2^D in every case.
In the first four rows all steering data are free. In the last,
a steering expression ready by six can carry at most one charged
row, and can do so only at a tap ready by ten.

The returned expression therefore needs at most **three** revealed
hints to force one missing digit per column. Send at most the actual
number of hints, as in passage-v1. With 66 or fewer jobs,
b + g ≤ 57 and b + 3 min(g,3) ≤ 63. This rules out nine ticks
on ports and ten on triad through delivery width six. The same
individual floors hold with only the four-target limit, even with
free delivery of all non-control jobs.

### The split message

At six instructions per tick, one anvil-v2 program can attain both
individual minima (10,11). It also needs at most four predicted
targets per tick. Here the oracle and the three-bit hint channel
cooperate. This is an abstract program, not an AArch64 binary.

Use four pairs and eight singles. Reserve two words that both arrive
by six in the aligned pair of schedules. For all the other words the
effective arrival waves, from five through nine, contain 4,2,4,3,1
words. Their mass is exactly 2^11. A binary reduction combines
2,2,3,3,2,1 pairs on the next six waves. The first two gates need
no hints. Each of the remaining eleven carries three bits of the
sum or XOR of the reserved words. Each job may retain a tuple.
Supply the other 31 bits by perfectly predicted late branches which
select the final combine. Return is the 57th instruction. The last
tests can resolve well after the answer is ready.

At width four these clocks have incompatible optima; at width six
they do not. Thus even the *existence* of a conflict can depend on
a front-end rule that does not bind on either of the two linked
completion schedules.

### Coding the last writer

Width seven presents at most 70 jobs through tick nine, but only
63 through tick eight. All producers of a result ready by nine
have issued by eight. The return itself need not have issued.
Distinguish two cases.

* If the entire answer expression misses a row in each column,
  transmit all branch decisions. At most 61 bits remain after eight
  mandatory loads and return. The receiver needs no hints.
* Otherwise it has a full column. The answer cannot be one tap:
  its two selectors only see replies through tick five and the
  tap itself sees at most two more rows. The value must be written
  by a gate among the first 63 instructions. Look only at that prefix
  (or stop at RET). If b controls and g arithmetic jobs were encountered,
  b + g ≤ 55 since at least eight loads had to be there. The b
  decisions identify a list of g candidate definitions. Encode which
  one returns, together with three hints. This costs at most
  2^b · g · 8^3 ≤ 2^63 messages since g ≤ 2^(g−1) for positive g.
  The encoder can spend even less. For the ith definition (one-based)
  transmit the smaller of the i actual hints so far and the three
  tree hints. The definition intervals have lengths 8^min(i,3),
  placed consecutively after the self-delimiting prefix decisions.

The cases together use fewer than 2^64 messages, excluding nine ticks.
The single program with 73 jobs attains ten ticks on both back ends.
This step accounts for selection *after* the last result is ready:
assuming the return register fixed at issue time would be stronger
than the model.

### The five-wide boundary

On a single record, try to make the value usable by ten on ports
and eleven on triad. Put both calendars on the same time axis as
in the joint completion bound: the price of a reply is based on
τ = max(ports time + 1, triad time). The expression is ready by
eleven on this axis. The first ten delivery waves on ports contain
at most fifty jobs. Again send either the complete path (at most
46 choices), or the prefix and a definition within it.

With L loads in this prefix and g gates, the latter case costs at most

    2^(50−L−g) ∑_{i=1..g} 8^min(i,H)   messages.

Use H=11 if L ≥ 9 and H=10 if L=8. The prefix itself tells the
receiver which to use. The maximum over L+g ≤ 50, L ≥ 8, plus
2^46, is below 2^64. Neither rounding the definition index to
whole bits nor paying all H hints for every possible writer would
suffice. The following gives the missing digit after at most H hints.

Take the deepest k through six with at most H joins. If k=6, every
unrevealed hint is supported by replies due by four, before the
first observation. The joint completion argument on the principal
taps suffices. Otherwise k is 3, 4 or 5. There are at least H+2
places at depth k+1. Put s=10−k, λ=2^s. Use these row weights:

| k | price | bonus B if q=0 | B if q>0 |
|---|---|---:|---:|
| 3 | 128 M₇ | 0 | 0 |
| 4 | 64 M₆ + 128 M₇ + B M₈ | 256 | 32 |
| 5 | 32 M₅ + 64 M₆ + 128 M₇ + B M₈ | 240 | 16 |

Here q counts wide jobs issued at zero on ports. For t=5,6,7,
M_t indicates rows outside the first t−4 scalar waves on ports,
at least 16−4(t−4)+q rows. M₈ uses the first five scalar waves on
triad; at least one row is missing. A wide tap ready at τ=9
implies q>0 if it contributes any row. For L=8 instead set B=0
and use for M₇ the rows outside **pairs** in the first four waves
on triad. In a full column the eight loads must each supply two
rows; a scalar single anywhere in the prefix would be impossible.
No later job can supply a row through τ=7. A pair consumes two
result slots, so triad can issue only one per tick. This raises the
guaranteed number of missing rows at seven from four to eight.

To include arbitrary address calculations, let A(t)=0 through s,
then A(t)=(2^(s+1)−λ)·4^(t−s−1). A four-source gate multiplies support
by at most four. A tap ready by t must fit the ceiling 2^t including
λ, the reply, and 2·A(t−4) for steering. This implies support at
most A(t), as 2^t−λ ≤ A(t) above s. For example, at k=5, q=0 a
wide tap at ten can cost 32 + 2·464 + 2·32 = 1,024, exactly tight.
In every case the column bill plus λ(H+2) exceeds 2,048.

Thus the joint deadlines are impossible at width five. With one
program chosen before knowing the clock, the exact upward-closed
frontier of aperture-v1 for every integer W ≥ 4 is generated by:

| W | (ports, triad) |
|---|---|
| 4 or 5 | (10,12), (11,11) |
| 6 | (10,11) |
| ≥7 | (⌊72/W⌋, ⌊72/W⌋) |

Only the first row uses linked implementations. The latter rows
are optima of the rival language.

## When an extra read saves a tick

### Phase and traffic

| Rule | Obligation | Reason |
|---|---|---|
| Inputs | Fourteen little-endian 64-bit words, no padding. | Fixed 112-byte record. |
| Result | Sum modulo 2^64 or bitwise XOR of the fourteen words. | The location of a digit within its column is immaterial. |
| Charge | All jobs, result and return from an empty scoreboard. Meet three deadlines and one read-capacity bound. | A load needed only to adjust timing still costs time and traffic. |

### Phase and traffic on AAPCS64

| Rule | Obligation | Reason |
|---|---|---|
| Arguments | X0 points at 112 readable bytes aligned to eight, without wrap. Return in X0. | Keep the eight-byte ABI proof even when testing aligned pairs. |
| Projection | Same Anvil program, record and file across phases. Seal the read result for the traffic theorem only. | Real scalar loads return data, not a calculation on the address operands. |

A read slot is room for one eight-byte row: LDR
consumes one, LDP and a wide probe two, even for a duplicate or a
discarded destination. Count capacity, not distinct addresses.

### Sealed reads and adaptive permutations

Use a restriction of the register machine when comparing read
budgets. **Sealed** means the values returned by a probe depend only
on the selected digits. It may still use two arbitrary expressions
to select any rows. Ordinary LDR and LDP return data, not an
arbitrary function of base register, index and data. A fused
address-and-data calculation must be justified separately. No
restriction is placed on register space or the choice of a probe
based on earlier values. Keep the original stronger rival for
the minimum time alone.

Here is the reduction that removes address dependencies **only when
the traffic budget is tight**. It applies whenever the answer needs
every position and is invariant under a separate permutation within
each column.

1. Change one digit. Indistinguishability on a path that skipped it
   would contradict the specification. Each column must have seen
   all n rows. With n slots, every reply is full and every column
   of addresses is a permutation.
2. Serialize each column in order of observation, respecting the
   order of a pair's two results. This is an injection on inputs.
   Equal tapes reproduce the same replies, hence the same addresses
   and branches from the same entry state. Full coverage recovers
   the original board. The ordering itself need not be sent.
3. Feed this tape to a second machine whose probes read consecutive
   slots of their prescribed widths. It obtains the original result
   with the same path of forms, register operands and dependencies.
   The per-column permutations preserve both word folds: transpose
   the byte contributions and use commutativity in each column.
4. Now erase steering from the value expressions. Sealing is crucial
   here: without it a probe could smuggle both address operands into
   the data result. A principal probe pays only for the rows returned
   at that probe. Charge each such reply a total of at most 2^t if
   available at t. The same binary-tree exclusion, including its
   treatment of hint and prediction bits, works on the serialized
   board. Timing obligations need hold only on the realized tapes.

This separates two ways of spending information. Paying for a
location with an adaptive address cannot buy extra data on a
read-once symmetric fold. Spending an extra read changes the
question: dropping or duplicating a row can break the permutation.

### rotor-v1: a hidden assignment

Use anvil-v2 with the ports completion resources and dependencies.
Present up to four instructions per tick from time zero; issue cannot
precede presentation. Also impose the following **release times**,
a model of rotations and delayed service. They are lower limits:
a load still has to find a real slot on the same calendar as
every other job. No earlier forecast is redefined.

Number just the loads in dynamic program order. The first three form
wave zero, the next three wave one, and so on. A short final wave
occupies the leading positions. The hidden phase a ∈ {0,1,2} is
constant throughout the call. In every wave position a is A,
position (a+1) mod 3 is B and the other is C. Mark only LDP as
paired. A wide vector read has its usual eight-tick scalar delay
and one result port. No job may issue before its wave number.

In each wave four return paths are shared by three positions:

| Position | Single result | Pair |
|---|---|---|
| A | 0 | 0,3 |
| B | 1 | 1,3 |
| C | 2 | 2,0 |

B and C have priority. Thus A collides if C is paired or both A
and B are paired. Without a replay, release B and C at the wave,
delay A by two ticks on a collision, and in that case send a replay
notice carrying A's pair bit two waves ahead. An incoming notice
only takes priority in a full wave. Replace C's bit by the notice
when testing for a collision. Delay the displaced C by two ticks
and a losing A by three; resolve these delays without sending
another notice. With a vacant position absorb the replay without
displacement and use the ordinary test. Ignore absent jobs.
These paths explain the release rule, not an additional reservation
resource. The two-step replay tail is a bounded approximation.

No late-job waiver: pay for *all* operations, including predicted
control, live and dead reads and return. Dead jobs count toward the
slot budget. Ignore split-line penalties. Use only line-contained
loads for the primary timing comparison. The favorable memory
assumption applies even to competitors with unaligned loads.
The model is for one hot call from a clear scoreboard. The same code,
entry parameters and input induce the same instruction path at all
three phases. A different legal calendar is allowed at each phase.
Phase is not exposed to the program.

### Carousel: a causal upper bound

On a single contiguous burst of loads followed by arithmetic and
return, present instructions as in relay-v1. Start the scoreboards
empty. Issue dispatch requests and all non-load execution requests
as in relay. Post a load's execution request on its rotor-v1 release
tick. Take older waiting requests first, then new dispatch and
non-load requests in program order, then the released loads in
read order. A request that cannot issue waits. No more instructions
are delivered than the four-wide prefix through that tick.

This is implementable without a suffix oracle. At tick k, the visible
prefix has up to 4(k+1) instructions. Every wave able to release by
then is determined by at most the first 3(k+1) loads. With loads
first, each is either present or known absent. Use that prefix at
every tick, including when replaying old requests. Audit the resulting
calendar against the releases for the full path, ports, dependencies,
presentation, transmission and program completion. Check termination
for each phase on every witness trace. The burst discipline applies
only to this controller, not to rivals in rotor-v1.

### The price of a tape

For a path with fourteen slots, take the latest reply time across
the three phases **for each individual port**. Expression readiness
under the pointwise maximum is no later than the maximum readiness:
use the common expression and distribute maxima through the gates.
If every phase meets ten, this merged clock has only 2^10 units.

Give each returned slot the power of two of its latest release
plus four, meaning 2^(4+release). Give each of the two rows of a
wide reply half of 2^(8+release) instead. For a pair each row has a
separate reply. The total is at least 1,040, by the local inequalities
below. This step eliminates only the load shapes. It does not
enumerate arithmetic, branches, probe addresses or schedules.

#### What must survive a change in the replay law

Divide charges by sixteen. Group read capacity into waves zero,
one, two, and everything later. Let the four groups carry a, b, c, d
slots and cost x, y, z, w. There are at least seven loads. The
first two waves are full. If there is anything after wave two then
it is full too. Use just these conservative prices:

| Group | Minimum charge |
|---|---|
| 0 | x ≥ max(a, 8a−25) |
| 1 | y ≥ 2 max(b, 8b−25) |
| 2 | z ≥ 4c; if c ≥ 4, z ≥ 8c−4 |
| Later | w ≥ 8d; if d ≥ 4, w ≥ 8d+8 |

One interaction survives. For a ≥ 4, c = 3 and d > 0, require
**x+z ≥ 8a−5**. Wave two then consists of three single-result,
single-slot reads. A pair in wave zero puts at least one of them
two ticks late in some phase. A wide first-wave probe already
pays enough. No exact identity of the delayed lane is needed.

Check the local prices on the first and third wave together, and
on the second and fourth together. Each earlier wave has 27 forms
and each later one at most 40, including incomplete and empty waves.
No other wave can affect these bills. Charge any remainder at its
nominal release. The linear inequalities and a+b+c+d=14 imply
x+y+z+w ≥ 65. This argument also applies to different releases that
supply these inequalities on the actual merged reply prices.

The interaction is material: at (4,4,3,3) the four independent
prices alone allow (7,14,12,24), totaling just 57. A cheaper bill
is not by itself a faster program.

#### The knockout test: rotor-direct

Keep the collision rule, delivery, job capacities, transmission,
terminal conditions, input, and competitors fixed. Discard the
notice after each wave. A delayed load still has to arbitrate for
all its resources when it becomes ready. This is a separate clock.
The frontier collapses to (10,10,10,14). This tests
whether replay changes the optimal program, rather than just the
tightness of the proof. Compare both implementations on hardware;
a model contrast need not produce a physical win.

The tape reduction and the resulting 1,040 > 1,024 gap leave a
missing digit per column after revealing at most twelve hints.
At most eighteen data-dependent binary choices can resolve by ten.
The message has at most 18+3·12=54 bits, short of the required 64.
This excludes a ten-tick deadline at all phases on fourteen slots.
The counting argument gives more. For each fixed correct sealed
program and entry file, the fraction of the entire input space on
which all three phases can finish by ten using fourteen slots is at
most 2^54/2^64 = 1/1,024. The fraction on which *any* phase can finish
by nine, with any traffic and even unsealed probes, is at most
2^51/2^64 = 1/8,192 by the ports bound. The union therefore covers
at most 9/8,192. The complement supplies a common input for *all*
the lower bounds. This uses counting measure on all 896-bit records,
not a distributional assumption about workloads.

### The four-coordinate game

A program offers (d₀,d₁,d₂,r) if on every input the path has
capacity ≤ r word slots and meets deadline dᵢ at phase i. Files at
entry are fixed independently of the record; the lower bound holds
for every such file. Vary the initial argument address in the ABI
theorem. Minimize componentwise. In particular this tests a deadline
on the worst phase, a bound on mean time over the three phases, or
a guarantee under any mixture of them. It does not combine the best
phase of one program with the best phase of another.

For either fourteen-word fold the frontier in the sealed
machine is (10,10,10,15) and the three rotations of (11,10,10,14).
This forces at least one extra read slot on ≥1,023/1,024 of
all records in any program meeting ten, without requiring an actual
duplicate read in an arbitrary rival: a partially filled slot
also costs capacity.

### Rotor measurements

Freeze the linked bodies and both workers before the scored launches.
On three fresh c9g.medium launches per worker use the 27-round,
single-user-counter protocol of the fold experiment. An instance is
a replicate, not evidence of a distinct physical CPU. Keep entire
runs including slow cases.

1. **Turn.** Time a ring of 32 hot records. The primary cells cross
   two operations with four 16-byte-aligned offsets 0,16,32,48.
   Also test the other four word-aligned offsets, changing placement
   around the ring, and independent calls. Report both gross user
   cycles and elapsed nanoseconds, no subtraction. Compare Prime
   against deleting its duplicate load, NOP, MOV, moving the load
   first or last in the load burst, changing the duplicate address
   or the destination to XZR, both Clang controls, the three Trim
   bodies and the two direct-model optima Hush and Jam. Trim2 keeps
   precisely Prime's live loads and changes the arithmetic tree.
   A paired win means strictly faster in both units. Require Prime
   to beat deletion, NOP, MOV, both displacements and both Clang
   controls in every primary cell for a successful intervention.
   Address and destination changes are placebos, not win targets.
   The bodies were selected with pilot timings; repeatability is
   not blind accuracy.
2. **Blind prediction.** In the same worker include one independently
   generated cohort, no timing-based selection. Cross the two
   operations, N = 8,10,12,13,14,15,16, each possible pair count
   and two tree policies: FIFO tournament and random adjacent contraction.
   Shuffle the loads and use aligned pairs. Use only the dependent
   ring at offset zero. Score each unedited time forecast against
   median cycles, publishing every miss above 1.2×. Use maximum
   completion across phases for rotor-v1 and rotor-direct. Compare
   with relay-v1 and triad-v1. No rounding, wrapper adjustment or
   per-trace model choice. Require no misses under rotor-v1 for a
   passing validation.
3. **Sonar.** Probe the proposed mechanism without folding the
   loaded data. On a separate worker put the next pointer in every
   word. Read two waves with all 64 single/pair masks, plus one
   trailing single. Select the first register from each of the six
   jobs in turn; use it for the next address through a six-tick EOR
   chain. Test the gross prediction including that chain, assuming
   equiprobable phases. Also follow the two waves with four singles
   instead of one. Race each reply in wave two against a reference
   word delayed by a fixed OR chain. Both copies equal the next
   address. An OR join followed by six EORs enforces the later
   dependency. The control joins the delayed reference with itself.
   Use an uncontested early pair or single for a nominal reference
   arrival at tick seven when possible. With one pair in wave zero,
   the predicted excess for the same lane two waves later is
   one third of a cycle: two ordinary six-tick arrivals and one at
   eight. Predeclare the lane by the position of that pair. Count
   correct lane predictions by strict maximum excess over the
   three lanes. Report negative and multiple-pair controls too.
   This tests a consequence of replay, not the existence of these
   ports or an observed phase register.

## Publication

The live results admit only level 6 or stronger time certificates with
an attained implementation-wide minimum. The proof must be replayable
against the exact linked code. Name the ABI, inputs, time boundary,
competitor machine, extra restrictions and unverified bridges. Show the
actual schedule or execution and the exclusion argument. Keep prediction
tests and their failures distinct from the certificate. A work bound,
a schedule for one trace, a solver status or a measured win cannot stand
in for these obligations.

# Byte scans

For a slice of n bytes at base b, return the first offset with a
matching byte, or n on a miss. An existence test need only distinguish
hits from misses. ASCII accepts exactly when there is no byte ≥ 128.
JSON escaping stops at the first byte below 32, double quote (34) or
backslash (92). Neither scan may read padding. A miss on an empty
slice costs no input observations.

For a positive sector width w, an observer may learn a complete aligned
sector per transfer, even at a partial edge. This is a relaxation, not
permission to over-read. On a miss, if a matching byte exists in the
alphabet, each sector intersecting the slice is essential. For n > 0
the least set runs from floor(b/w) through floor((b+n−1)/w) inclusive.
A full call may also need other observations. These are input bounds,
not clock certificates. Under unit-width probes, stop at the first
hit or after the final byte. This attains the worst-case bound n.
The probe trace counts input reads only. The witness issues no writes
and leaves memory intact. A program may use a different path for each
input; it must meet the bound on all of them.

# JSON escape prefix

Use the [ordinary function rules](#ordinary-functions). Return the
length of the maximal prefix that needs no escaping when writing the
contents of a JSON string. This is a byte operation, not a UTF-8 test.

### JSON prefix function

| Rule | Obligation | Reason |
|---|---|---|
| Inputs | A readable slice of 0 ≤ n < 2⁶³ arbitrary bytes at any alignment. No wrapping or padding reads. At zero length, no pointer dereference. | Rust slices fit in isize and need no readable tail. |
| Result | Return the first offset of a byte below 32, a double quote (34) or a backslash (92), or n on a miss. Leave caller memory intact. | The serializer needs the exact first position to preserve fragment boundaries and escape callbacks. |
| Charge | Minimize the number of 32-byte read windows for each length and first-match position. Include every data read from entry through return. | Count demand for operand data, independently of alignment, latency or cache residency. |

### JSON prefix function on System V AMD64

| Rule | Obligation | Reason |
|---|---|---|
| Arguments | Enable AVX2, BMI2, AVX-512BW and AVX-512VL, including OS state. RDI points to the slice, RSI holds its length. Return the unsigned offset in RAX. Keep the input disjoint from the return slot and the 128-byte red zone. | Byte masking permits an exact short read. The stack reservation admits nonleaf implementations. |
| Projection | Map every data read to paid contiguous windows, including constants, spills, helpers and implicit reads. Two callers may differ only in the entry return slot. | The function cannot infer the continuation or unread input from other entry state. |

### JSON prefix inline region on x86-64

| Rule | Obligation | Reason |
|---|---|---|
| Inputs | RDX points to a slice of RCX bytes (0 ≤ RCX < 32), at any alignment. Same CPU features as the function. No padding or wrap. | The caller provides a slice, no stack or continuation. |
| Result | Fall through with the same escape offset in RAX. Preserve memory and every register except RAX, vector registers 16–19, K1 and arithmetic flags. | These are exactly the clobbers of the Rust assembly block. |
| Charge | Minimize 32-byte read windows from entry to fall-through for every length and answer. Apply the common projection rule to any implementation of the region. | No return-address observation is necessary. |

The region optimum is zero for an empty input and one otherwise.
An all-zero mask suppresses the memory access. The projection tracks
64-bit integer registers, 32 byte lanes per vector, the low 32 mask
bits and consumed flags. Untouched registers, wider lanes and effects
outside the projection require faithful instruction semantics. The
region is self-contained, with no alignment or address constants.

## Window accounting

A width-w window pays for at most w consecutive bytes at any address.
Charge each read operand separately. Split wider reads, noncontiguous
lanes and repetitions into windows covering the accessed bytes. An
unaligned contiguous 32-byte read costs one at width 32, even if the
physical transfer crosses a boundary. A repeated read pays again.
Charge return-address loads like any other data access. Exclude code
fetch and register-only computation. For a lower bound, grant even an
entire window per observation without licensing an out-of-bounds read.
This is a separate objective from aligned sectors and model cycles.

For an answer i, let d = min(n, i + 1). A correct scanner must determine
all d prefix bytes as far as the escape predicate is concerned. Every
one can change the answer on its own. Offsets 0, w, 2w, … below d
are pairwise too far apart to share a window. In particular, at least
⌈d / w⌉ windows are necessary. For each n and i take a legal caller
with the input far enough from the return slot that no one window
covers both. One additional window is necessary to distinguish the
two continuations. The optimum is 1 + ⌈d / 32⌉ for width 32. This is a
maximum over caller placements. Competitors must implement the whole
function, not just one length or answer. A saving in another class
cannot offset an expensive run.

The 128 bytes are a minimum reservation, not a maximum frame. Both
programs get the larger declared stack extent. Restrict to callers
providing it, without changing the result or the objective. For every
length in scope, require a placement in that domain with all input
values and two independent continuations. No 32-byte window on that
placement can intersect both the slot and input. On this family,
agreement on the paid windows must permit the same return value and
continuation. All input-independent state is free for the lower bound.

An empty input costs just the return load. For 1–31 bytes, a
zero-masked load reads the contiguous active prefix in one window.
The first inactive byte is zero, so the same classifier finds the
length on a miss. Inactive bytes must not be read. For longer inputs
the witness loads consecutive full blocks until a hit or the last
block. If fewer than 32 untested bytes remain, end a full load at the
end of the slice. Only bytes already known clean are repeated.
The loop stops at the lowest matching lane and uses no lookup loads.

## Caller policy

The Rust caller accepts arbitrary lengths. Dispatch only when all
required features are available; otherwise use the stock scan.
On a valid UTF-8 string only ASCII can trigger a split. Retain the
original sequence of nonempty fragments, escape kinds and writer calls,
stopping at the first error. For each native scan use the inline region
below 32 bytes and the full function otherwise. Empty fragments need
no scan. A scalar loop may finish a run after the first hit.
The ELF check binds the full symbol and each live inline range. The
assembly operands, dispatch, control flow outside the ranges, and
formatter are caller obligations. Include them in serializer time.

For compact `to_vec` and its `to_string` caller, a private in-memory
sink must append each write to the prior output in order. A successful
write accepts the full slice; flushing has no effect. Return the same
bytes or propagate the same serialization error. This comparison is
for serializers whose output does not depend on the private Rust writer
type, allocation pattern or addresses. Keep user-supplied writers and
pretty-print sinks unchanged. The region certificate covers no copies
made by the sink. Compare with the same sink and the original scan to
separate the two effects.

# Motion estimation

Use the [ordinary function rules](#ordinary-functions). The payload
represents public memory; private stack is a disjoint segment and may
change.

### Motion function

| Rule | Obligation | Reason |
|---|---|---|
| Inputs | Two 16×16 blocks of unsigned bytes. Each row at base + y × signed stride must have 16 readable bytes without wrap. Either stride can be negative or zero; overlap and identical pointers are allowed. | Rows in video frames can run in either direction and start at arbitrary pixels. |
| Result | Return the sum of all 256 absolute differences as a C int. Preserve caller memory. No padding reads. | Match the unaligned 16×16 SAD interface. |
| Charge | Minimize worst-case reads of aligned 16-byte sectors. Each operand pays for every sector touched, including reads in helpers and of tables or stack. | Isolate read traffic. Computation and register return are free. |

### Motion function on AAPCS64

| Rule | Obligation | Reason |
|---|---|---|
| Arguments | X0, X2 = pointers to row zero; X1, X3 = signed byte strides. Return in W0. | The upper half of X0 is outside the C int result. |
| Projection | Assume faithful A64 execution, ordinary memory supporting unaligned loads and replay from charged sectors. | A single row load may touch two sectors without reading any neighboring pixels. |

Decode the linked A64 witness as a straight-line sequence ending in
a single return. Execute each group of four instructions as
follows. Load both rows at the current addresses and
advance the pointers modulo 2⁶⁴ by their respective register strides.
Take unsigned byte absolute differences. Widen adjacent pairs into eight
halfword sums on row zero; add those pair sums to the eight accumulators
on later rows. No halfword may overflow. Widen and sum the eight final
lanes, move the 32-bit result to W0 and return via X30. Require each
load to coincide with a declared 16-byte row and log
the sectors in execution order. The final projection ignores volatile
vector registers. Faithfulness of the instruction semantics, address
permissions and ABI projection to hardware is assumed. The transfer
objective makes no cycle or speed claim.

# Page reconstruction

Recover a missing page of a five-member RAID-5 stripe. Four 4,096-byte
pages A, B, C and D survive. For every byte index i in [0,4096), write

    O[i] = A[i] xor B[i] xor C[i] xor D[i].

This covers rebuilding parity and any one data page. Contents are arbitrary,
including the initial output. No invariant relates the four surviving pages.

## x86-64 region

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

## AArch64 region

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

## Function contract

Use the [ordinary function rules](#ordinary-functions). The C signature
passes the output first, then the four inputs.

### Page function

| Rule | Obligation | Reason |
|---|---|---|
| Inputs | Five disjoint 4,096-byte pages aligned to 4,096 in ordinary write-back memory. All readable, only out writable. Arbitrary contents. Valid nonwrapping one-past addresses. | Fix the layout without hidden padding or aliasing. |
| Result | Write the bytewise XOR of the four inputs to out. Only out may change. | Reconstruct any missing member, even if out already holds the answer. |
| Charge | Minimize worst-case model cycles, first instruction through return. Include every sector touched by each operand, even for implicit and bulk operations. | Compare all callee work on the same call. |

### Page function on AAPCS64

| Rule | Obligation | Reason |
|---|---|---|
| Arguments | X0 = out; X1–X4 = inputs. | Five pointers in base PCS order. |
| Projection | Assume faithful A64 execution and event projection. Account for changed bytes in 16-byte write sectors. | On a stripe that changes every output byte, both read and write demand constrain price. |

### Page function on System V AMD64

| Rule | Obligation | Reason |
|---|---|---|
| Arguments | RDI = out; RSI, RDX, RCX, R8 = inputs. | Five pointers in System V order. |
| Projection | Assume faithful x86 execution and 32-byte sector accounting, including implicit reads. Two callers can differ only in the return slot. | Returning to the right caller requires information beyond the input pages. |

For a projected witness the input buffers are immutable, the output is a
separate page, and the frame records caller observations outside the
slice. The public memory frame includes all still-live caller stack
bytes. Private stack is a separate segment;
the AMD64 return slot is a single separate word. An adapter
must map each segment to disjoint physical storage with the declared
headroom. Bases and strides constrain entry, not the post-call
contents of argument registers. Code and continuations denote valid
entry points. The ABI, address-to-segment mapping, effective permissions,
unmodeled state and ELF extraction remain external assumptions.
Competitors need not use the witness instruction slice.
Their execution and accounting must cover every effect, even implicit
accesses. The proofs do not require a particular epilogue.

For the page-function transfer theorem, partition the store into input,
output, caller frame, return-address bytes and unrestricted auxiliary
cells. A machine starts with the registers but not the AMD64 slot;
reading the slot is an ordinary memory access. Initialize auxiliary
cells independently of the varied data. A read or write of k cells
must fit in that event's charged byte budget; projection retains each event's
read and write demand. The operational proof permits arbitrary branches,
scratch writes and computation, even beyond the platform's permissions.
Mapping an actual execution to this machine is an external obligation.

The clock consumes traces, not arbitrary machine code. A rival needs no
witness decoder: even an unsupported opcode may use any event description
satisfying the accounting laws for the lower bound. This need not supply
a unique point prediction for that opcode.

The function write bound uses the same call as the read bound. Set the
first page to 0xff and the others and old output to zero. Every output
byte must change to 0xff. Even a bulk set or a line zero counts each
sector it writes. A transfer here is a unit of model demand, not a
prediction of the number of store instructions or physical transactions.

The archived harnesses repeat a stripe on contiguous warm pages.
After warmup the output already equals the answer. Caller overhead
is included in the measurements. These are not entry restrictions
on the certified functions.

The full-call prices use the existing clocks with distinct trace boundaries.
A64 RET is a four-byte branch reading the link register. On Zen 2,
VZEROUPPER is a three-byte vector operation clearing the upper halves of
the sixteen YMM registers (read the preserved low halves before writing
the enclosing names); RET is a one-byte branch reading one aligned
stack slot and updating RSP. Neither changes the output. A single transfer
may reveal up to 32 input bytes on Zen 2, or information about the return
slot. Even granting 32 arbitrary byte observations per read and charging
just one observation to distinguish two continuations, 16,385 observations
require 513 reads. This argument concerns an independently callable symbol,
not a caller-specialized jump. Round once per invocation, not across a
batch. A64 holds its continuation in X30.

## Region certificates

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
through v4 add four cycles to the region for this harness only. Keep
this validation independent of the full-function theorem.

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
This existential service law works for a per-trace lower bound. For
a worst-case certificate the expensive run matters: bound work by
r times the rival's worst-case time on every legal run, not just
one convenient execution. Use one objective throughout, including
the caller and input policy.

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

## Register scoreboards and elastic schedules

An instruction has an ordered dispatch and an execution. Each occupies
its prescribed resources on its start tick; both have positive delivery
times. Dispatches are nondecreasing; a dispatched instruction may execute
immediately. Each operand denotes the **latest earlier writer** of its name,
or a ready live-in. Execution waits for all those writers to deliver. Read
all sources before binding any outputs. This implements true dependencies
with perfect renaming: neither reuse of a name nor a predicted branch
orders unrelated executions. Model barriers, address dependencies,
forwarding and other compulsory orderings with additional names or
expand them into more instructions. Finishing requires every job.

A certificate may summarize a cut through this graph by an upper bound
on the last dispatch time and one on the delivery time of each live
name. Suffixes may rely on those bounds. A cut does not drain the
machine. Jobs on both sides can still contend.

Account separately for each (resource, absolute tick). A balance is
a nonnegative integer at every such cell. A segment can advance from
one balance to another only if the increase in **every** cell pays for
all its reservations there. Internal balances cancel over concatenation.
A stream of calls may take its balances from a single cumulative curve
indexed by a progress counter. Require the increase over every prefix
to fit the physical budget. For a train, also require a proof after
folding all the cells modulo the proposed period.

## Long ASCII / Sieve / aperture of the call

### ASCII function

| Rule | Obligation | Reason |
|---|---|---|
| Inputs | Any n bytes at p. Only [p,p+n) is readable input. Q = ceil(((p mod 16) + n) / 16) ≥ 176. | Seven compressed pairs buy enough dispatch slots for entry and exit. No padding, alignment or prior validation. |
| Result | Return 1 if every byte is below 128, else 0. Preserve the input. | A positive answer suffices to borrow a UTF-8 string. |
| Charge | Independent hot calls, through the return. Minimize worst-case interval over contents at fixed p and n. | Stream processing with the next pointer and length ready. |

### ASCII function on AAPCS64

| Rule | Obligation | Reason |
|---|---|---|
| Arguments | X0 = p, X1 = n, W0 = result. SVE available, n ≤ 2^63−1, p+n < 2^64. | Linux base PCS, non-wrapping Rust slice. |
| Projection | Charge every active input sector. Replay the return on agreement there. Only the low 16 SVE bytes affect the result. | Account for adaptive tests and masked edges. Timing assumes 128-bit SVE. |

### Neoverse V3 / sieve-v1

Optimistic independent-call throughput on ready L1 data and hot code,
128-bit SVE, no interference. Include setup, all path control, final
test and return. Predict the whole control path perfectly. Schedule
register dependencies as above. Each operation uses one of ten ordered
dispatch slots. Admit at most six loads, four control transfers and five
SIMD operations at dispatch per tick. The SIMD group consists of vector
loads, vector stores and vector computations, including comparisons from
vector to predicate. A predicate-only operation does not use this group.
These combined limits are hypotheses, not a claim about physical ports.

| Execution | Delivery | Issue resources |
|---|---:|---|
| Load X or smaller | 4 | read, address, result |
| Load X pair | 4 | read, address, pair, two results |
| Load Q or masked byte vector | 6 | read, address, result |
| Scalar store | 1 | write, address, data |
| Vector store | 2 | write, address, vector |
| Simple integer or flags | 1 | integer |
| Vector or vector compare | 2 | vector |
| Predicate synthesis | 2 | predicate |
| Branch including test-bit and return | 1 | branch |

Per cycle issue up to three reads, two writes, four addresses,
two store data, four load results, two load pairs, six integer,
four vector, one predicate and three branch operations.
Each load observes at most one **aligned 16-byte sector**. Split
crossings and wider accesses, including implicit or helper accesses.
Pay for the actual active sectors of a masked operation and at least
one operation even for an empty mask. Each store commits at most
16 bytes. Do not assume that an unaligned load avoiding a line boundary
really needs two issues. The split rule and the SIMD limit are
independent of the tested function.

Rivals can present arbitrary accounted executions, with arbitrary
operation functions and fan-in. Require that a trace on an all-ASCII
input, with its observed sectors fixed, can be replayed with the same
answer. Input-dependent control, helper work and temporarily saved
registers are allowed. No ISA enumeration or assumed reduction tree.
As with issue-v1, coverage of arbitrary hardware code by these rules
is a projection assumption. The cost is worst over contents at fixed
address and length. Control variation, the timing of a particular
caller and cache fills are separate experiments.

### Sieve witness

The first and last sectors use WHILELO.B and zeroing LD1B on their
respective nonempty intersections with the slice. Six full Q loads
complete eight vector accumulators. Partition Q−8 as 12k+r with r<12.
Each iteration reads four triples of two Q loads and one X pair;
accumulate OR into eight vector and two scalar chains. Select groups
of 8, 4, 2, 1 Q loads for the remainder with TBZ. Combine the scalar
accumulators and mask the high bit of each byte. OR the vector chains
and compare signed bytes against zero under PTRUE VL16. CCMP tests
the scalar mask when no vector sign bit is set; otherwise it clears Z.
CSET returns Z. The instruction projection may retain just the OR
of byte sign bits in data registers: it commutes with both kinds of
OR, masking, zeroing and the final zero test. Keep exact address,
count, flag and branch semantics on the executed path.

With a the number of sectors already admitted, reserve the i-th
sector read at tick 15 + floor((a+i)/3), starting at i=0. The first
eight loads in program order are the two edges then the six full
vectors. A pair ends every loop triple. Charge the extra result to
the first position in its tick. Three dispatch cycles cover entry,
seven per pair for the first fourteen iterations, four per remaining
iteration, and at most six for the exit. The body can keep issuing
while dispatch crosses a call boundary. The target is an interval
of Q/3 cycles, and a constant additive fill and drain cost on **any**
finite mixture of legal lengths, alignments and contents.

### Rust boundary

For every valid Rust byte slice b, `accelerando_sieve::is_ascii(b)`
returns the same Boolean as the slice method. `from_utf8(b)` returns the
same borrowed string or the same `core::str::Utf8Error` as
`core::str::from_utf8(b)`. In particular, neither the valid prefix length
nor the error length is relative to a resliced buffer. No allocation,
copy, padding or change to the input.

The adapter admits the linked function on little-endian, 64-bit Linux
AArch64 with SVE available and at least 2816 bytes. Require an ordinary
base-PCS call and a non-wrapping address range. A compile-time SVE target
suffices; otherwise use standard-library feature detection, or decline
admission if unavailable. All loads and predicates that affect the result
use only the first 16 lanes; WHILELO counts are between one and sixteen,
and the final comparison uses PTRUE VL16. Correctness for longer vector
lengths assumes that projection. Timing predictions require 16 lanes.

Both adapters can reject the ASCII fast path on finding a high bit
in the first 64 bytes. Trust an affirmative ASCII answer only: each byte then
encodes its own Unicode scalar in one byte. Delegate every other case
to the standard validator on the original slice. The compiler, runtime
feature detection, linker, ABI bridge and correspondence of the standard
library to UTF-8 are integration assumptions. The optimality claim ends
at the assembly return, not at the Rust call site.

### Sieve measurement boundary

Single-threaded Linux AArch64 on a Graviton5 c9g.medium. Count user
core cycles and retired instructions as a pinned group, recording enabled
and running time. Reject multiplexed groups. Compare repeated independent
calls by gross median cycles per record over 27 shuffled rounds per launch.
Warm each cell before its timed burst. Include the outer loop, opaque call
and consumption of the result. Do not infer isolated latency from this.
Test the scanner interval on repeated all-ASCII slices separately from
any application timing. Ratios are baseline / candidate.

The borrowed validation task observes success, and both Protobuf tasks
decode a google.protobuf.StringValue wire message with prost. Merge
clears and refills one preallocated String; decode creates a new String
and drops the previous one. The offset controls the **wire** alignment,
not the destination of the copy. Keep prost's copy, merge, guard and
rejection logic.
Vary only the validator. Consume the returned status every time. Before
timing check the scanner and both public adapters on valid and invalid
inputs, including exact standard errors; verify decoded values and
rejection against the stock parser. The basic SIMD control suffices for
the status-only use but cannot supply a drop-in error value.

Use synthetic records to control length, alignment and text class.
Report them separately. The mixed-length task cycles through a shuffled
table of distinct messages; its larger working set is outside the
repeated L1 timing model. Timings do not establish the prevalence of
any class in production.

Before scoring the releases, fix two builds (generic Linux AArch64 and
Neoverse V3), three fresh launches per build and panel. Measure both
user cycles and wall nanoseconds. On each build and launch take a median
over all 64 starting offsets of a 4096-byte ASCII payload. At each
offset compare with the best control for that offset and metric;
exclude the bare function, which needs its caller to check admission.
Require at least 1.10× for public ASCII and borrowed validation,
1.02× for merge and 1.00× for decode, on both metrics. Also require
1.05× for the shuffled 128-record ASCII workload in borrowed validation
and merge. Score mixed scripts, sparse high bytes, errors, other lengths
and the shuffled decode separately. These tests concern **adoption**,
not the clock. Score the clock against gross bare cycles on every fixed
all-ASCII slice through 16384 bytes, separately per launch. Any factor
above 1.2 fails. No latency subtraction, pooling hosts or relabelling
replications as blind forecasts.

# Arrivals and deadlines

Give each independent request a release tick a and an integral demand q
for one resource of capacity w > 0 per tick. A request cannot start
any job before its release. Equal releases break ties in input order.
Expose the released prefix, including shapes but no input data or
future arrivals. There is no charge for computing a schedule. Compare
the time until all jobs of the prefix finish. Rivals can interleave
calls arbitrarily and know the future. No sharing results across calls.

Count service slots, starting at zero. With cursor b initially zero:

    open = max(b, a × w)
    b    = open + q
    D    = ceil(b / w)

Every suffix of a nondecreasing release list must fit its demand
after its own first release. D is the largest resulting lower bound.
It applies separately to each prefix, even to the completion of
that prefix in a longer execution. If every use of the bottleneck
precedes route completion by at least h further ticks after its
service tick, a nonempty prefix needs at least D + h. This is a
clearance after the last use, not a latency tax per request.

Compare **ordered delivery**: a partial result is available when
its entire prefix can be delivered. For a request released at a,
subtract a from both prefix completion times before taking a ratio.
In particular, if the service certificate gives D + k, the gap is
at most k − h when k ≥ h. A single request costing q service slots
forces D ≥ a + ceil(q / w) for any prefix containing it. Thus an
additive gap fits inside 10% once ceil(q / w) + h ≥ 10(k − h).

On the constructive side, give a request the consecutive slots
[open, b) of a periodic reservation calendar. An empty slot remains
unused. The scheduled work can extend beyond its slots but each
resource reservation must be paid for at its **actual** tick. Prove
legality, no anticipation and a finite fill-and-drain bound D + k.
The controller may compute its actions from the released shapes only.
For a bounded execution window count each normalized operation from
dispatch through the tick before retirement. Fixed retirement age H
requires execution complete by dispatch + H; a dispatch limit B then
allows ordered retirement with at most B retirements per tick and BH
operations in flight. Unless separately specified, the completion
boundary is the last job finish, not reclamation of its window entry.

## Transferable reservations

A block may carry unused reservations across a seam, by resource and
absolute tick. Give it an incoming and outgoing balance (each itself
a plan). In each cell require the block's draw plus its outgoing balance
to fit its incoming balance plus its segment of the rail. At a join
identify and cancel the common balance. A complete call receives
no balance at entry. Never aggregate different resources, round a
segment's length up or spend a late slot on an earlier tick.

## Widen

### Widening function

| Rule | Obligation | Reason |
|---|---|---|
| Inputs | n naturally aligned elements of 8, 16 or 32 bits at p. A separate naturally aligned output at d for n elements of 16, 32 or 64 bits, strictly wider. Little-endian. Q ≥ 26. | Three full laps after peeling two edge sectors. No padding. |
| Result | Write the exact zero or sign extension of every input. Preserve all other memory. | Native integer promotion. Unsigned byte to halfword is also Latin-1 to UTF-16. |
| Charge | Minimize worst-case independent-call interval over contents, including old output. Include control and return. | Output buffers may already contain live values. No assumed initialization. |

### Widening function on AAPCS64

| Rule | Obligation | Reason |
|---|---|---|
| Arguments | X0 = p, X1 = n, X2 = d. No return value. Require SVE. One symbol per extension. | Base PCS. No scalable arguments or alignment beyond the types. |
| Projection | Each changed byte belongs to an aligned 16-byte sector paid by a store. Both ranges end strictly below 2^64 and do not overlap. | Bound output transfer capacity independently of the instruction or algorithm. |

Write S and T for source and destination bytes per element, L = 16/T,
and Q = ceil(((d mod 16) + nT) / 16). No access beyond either extent,
even within a readable page. In each T-byte output retain the S source
bytes. Fill the remaining bytes with 255 for a signed extension of a
negative source, 0 otherwise.

### Neoverse V3 / cast-v1

Use the same conveyor, supplies, durations and independent-call
assumptions as sieve-v1. Normalize each contiguous load of at most
16 active bytes as one read without a sector split. In particular one
SVE extending load takes one wide operation, latency six, including
conversion. For stores split at each 16-byte sector boundary. A vector
store uses the vector rather than the scalar data path. Lower a store
pair to two adjacent vector store operations with a common base and
the respective data operands. They may dispatch and issue separately.
There is no fee for an address offset embedded in the instruction.
Require all true register, flag, memory and control-value dependencies;
allow renaming, correct forecast of the path, and forwarding at
completion. Disjoint writes need no store-to-store order edge. No
initial input advice, reuse between calls or invisible helpers.

The measured machine might combine unaligned stores or steer vector
work differently. Also consider a weaker exclusion: permit a store
to affect any 16 bytes. Its floor depends only on output size, not
the address. Keep these claims distinct. For any source the adversary
can initialize each destination byte differently from its answer.
This needs no control of any other entry state.

### Widening witness

The first masked load and store move h = L − (d/T mod L) elements.
The last masked pair moves u = 1 + ((n−h−1) mod L). A full step
reads L elements with zero or sign extension to one vector. The
mask PTRUE VL(L) selects exactly L lanes. A pair of steps writes
two successive 16-byte sectors with STP. The loop processes eight
full sectors per lap. Test the 4, 2 and 1 sector bits of the residual
to select the remaining blocks. The low bits of the failing biased
subtraction already hold the residual. No instruction depends on
the sign or value of a data byte. For SVE vector lengths above 128,
assume preservation of the low 128-bit projection. No wider predicate
lane is active: both WHILELO counts are between 1 and L.

Number the output sectors in the service queue, including both
partial edges. With sector index j, issue its load at tick
floor(j/2)+4 and its store at floor(j/2)+10. Dispatch and integer work
must also fit. Prove an end-to-end interval of Q/2, an additive bound
of eleven ticks on any released prefix and a finite retirement window.

### Pair fission

Experiment on the projection itself. At any subset of static store
pair sites replace STP by the two STRs in address order. Recompute
each branch displacement in words. Private ordinary memory: no
intermediate observer, external writes or partial faults. Preserve
each successful fetch path through the same return and the entire
final state. Require **identical normalized operations**, not just
equal total work. The original path must use no more instructions.
If the two binaries differ in speed, no refinement downstream of this
projection can distinguish them. This is a test of the projection,
not evidence of a competing lower modeled price.

For general edits, map source word boundaries to target boundaries
starting at zero. Assign each source site a positive expansion width.
The expansion must fit at its relocated address. A live instruction
must take the source state to the same successor state at the mapped
successor address. Map the final return to the target return. For
each expansion preserve a specified projection of executed events.
Then every finite successful path through the source image has a
corresponding target path. Deterministic totality additionally
requires uniqueness; an edit is not permission to drop a bad path.

### Widening trials

One static executable per panel and compiler target. Fix the worker
digests before measuring. Same singleton c9g.medium, cache state,
counters, rejection rules and ordered 27-round medians as the ASCII
study. Three fresh launches per executable. Generic and Neoverse V3
Rust code generation; always give the C control Neoverse V3. The Rust
API requires at least 2048 bytes of output for SVE dispatch. The
`encoding_rs` comparator is 0.8.44 at default stable features. Score
per launch. No subtraction or pooling.

* Twist: the twelve conversions. For each, 8192 bytes of output
  at sixteen natural offset pairs, four varied lengths near it
  and four control sizes. Time the bare STP and split STR bodies,
  public wrapper, idiomatic Rust loop and restrict C loop. Compare
  both bare bodies to Q/2 on **all** fixed 4096–16384 byte outputs.
  The 1.2 factor is an empirical gate, not a model theorem. Report
  the physical spread between the two forms separately, with the
  unaltered forecast of a tie. The joint clock cannot predict any
  spread; flag differences over 5% in either direction.
* Folio: Latin-1 to UTF-16. Include `encoding_rs`, NEON and
  vector-length agnostic SVE intrinsics as additional buffer controls.
  Also compare producing, observing and dropping an owned vector via
  append to a new Vec against collecting a mapping and allocating
  plus `encoding_rs`. Primary input: 4096 bytes, 64 natural offset pairs.
  Also report longer and shorter lengths, two orders of 128 matched
  shapes (3842 to 4350 bytes), 128 short records, and a rotating
  working set (4 MiB of input plus 8 MiB of reusable output).
* Adoption: for each 8192-byte fixed output, compare public dispatch
  with the fastest non-Accelerando control, separately by elapsed time
  and cycles. For the owned comparison include allocation and free in
  all contenders. Require ≥5% throughput gain on **both** median ratios
  per launch, separately per conversion in Twist, separately for buffer
  and vector in Folio. Neither a speed win nor a replicated model fit
  promotes predictions on other kernels to theorems.

For fixed inputs alternate two hot source arrays so each reused
output sector has a different answer on each call. Source bytes
alternate high bit between the two arrays. Warm before each measured
burst. Include the indirect call loop. Check the retired count of
each fixed bare body against its exact path length plus 11 harness
instructions per two calls, allowing 500 instructions **per burst**
for meter and boundaries. Before opening the counters, check all
buffer kernels at both ends of protected pages and verify slice and
vector behaviour on both sides of the dispatch threshold.

# Intermittent service

In a service calendar, an **opening** is a wall tick when the bottleneck can supply its full
width. Let A(t) count openings strictly before t. Assume the opening
sequence is infinite, with no lower bound on its density. No advance
warning. Each opening must be able to fund the original calendar at its
corresponding logical tick. Between openings the bottleneck supplies
zero; the other resources can still operate. All base durations,
edges, retirements and releases are measured in wall ticks unless
explicitly counted in openings. No pausing an issued instruction.

Use this experiment for clocks with all reservations at offset zero.
The controller sees the release prefix and current opening bit, never
the future. Stamp each arrival at a with A(a), and at opening t perform
logical step A(t). On a closed tick start nothing. The controller may
deliberately leave resources idle. Its opponent need not: grant the
opponent every wall tick, even between openings, and full foresight of
the openings and inputs. A matched stream and opening sequence are common
to both. No program-specific throttling.

For a prefix compute D in opening units using the stamped arrivals.
Any rival must have seen at least D openings by its wall deadline. A
witness with a bound D + k finishes by the end of the (D + k)th
opening. Bound the wall-time gap only under an additional assumption on
how long it can take to see k more openings. Counting openings alone
cannot price that gap in wall ticks. These inequalities apply to every
ordered prefix, including its completion in a longer stream.

Apply the same rule to Sieve with the read port in place of the
write port. On ASCII inputs give each request Q slots at width 3.
Count the three final ticks of read clearance in **wall** time.
A rival finishing by d must have D openings before d−3. The
controller needs D+47 openings in all. Under constant supply this is
a prefix gap of at most 44 ticks. At Q ≥ 1309 the elapsed time
from that request's release until its prefix finishes is at most
11/10 of the competing elapsed time, even with gaps between requests.

For a general capacity function b(t), not necessarily binary,
a request with release a and demand q advances the cumulative
slot cursor from c to max(c, sum_{t<a} b(t)) + q. The resulting
cursor cannot exceed the supply strictly before the completion
deadline minus the mandatory clearance. This lower bound does not
require an opening calendar.

# Crucible

## Inventory

Treat an output sector as one address with a payload of w bytes.
A **touch** is one transfer to that address, even if it changes no
bytes. A **mint** is a payment for making one sector payload available.
These are two different currencies. A minted value can be used any
number of times. Start with a specified stock of free payloads.

Require a frame outside the list of touches. If a sector changes in
every byte and is touched exactly once, its final payload must be
in the original stock or among the mints. Permit arbitrary merging
on multiple touches. Even let a competitor use tomorrow's mint today.
This relaxation composes: the second segment can start with the
first segment's stock and mints.

For Q distinct sectors changed throughout, with distinct final payloads
outside the initial stock, any execution spends at least Q touches and
at least 2Q touches plus mints combined. In particular, making extra
writes to avoid computing whole payloads is not automatically a way to
win. At prices m per mint and w per touch, every execution spends at
least Q(w + min(m,w)). When m ≤ w and the bill is tight, w > m forces
exactly Q touches, and m > 0 then forces exactly Q mints.

## Activity budget

Independently of the ordinary clock, put one charge at the start of
each job. Impose a token bucket: for **every** half-open interval of
L wall ticks the sum of charges must not exceed rL + B. Here r > 0 is
the refill per tick and B the burst credit, in points. Include all
overlapping calls, including both sides of a block boundary. This
rule allows the full credit at time zero and never banks more by
waiting. Scalar control consumes its usual time and resources even
when it incurs no points.

For an ideal calendar, suppose each interval of n logical ticks costs
at most (n + h)A/g, g > 0. Use wall tick

    floor(i × max(A, gr) / (gr))

for starts at logical tick i. Keep durations and edges in wall ticks.
When reservations are immediate and the ordinary supply constant,
this preserves ordinary legality. Use B with gB ≥ (h+1)A.
Do not round each lap or start a fresh bucket at a call boundary.

Measure sustained independent-call throughput, including entry
and return. A sharp rate requires matching affine bounds for
arbitrarily many calls: a joint upper calendar with one additive
latency allowance, and an exclusion with one additive burst allowance.
Neither allowance may grow with the number of calls. No common period,
order, response deadline or implementation is required of rivals.
Every call starts from its own input and initial inventory.

For a variable refill let V(t) be the supply strictly before t.
Use V(b)−V(a) in place of r(b−a) for interval [a,b). For an ideal
calendar burning at most T > 0 points per tick, take B = T−1 and
0 ≤ V(t+1)−V(t) ≤ T, with unbounded cumulative supply. Count
ceil(V(t)/T) openings before t. This gives an online policy with no
forecast of state changes. It need not fit actual walls outside that
envelope. In particular excess supply on fast ticks can benefit a
rival that moves work between phases: do not simply clamp the refill
to T in a lower bound.

### Aligned widening function

| Rule | Obligation | Reason |
|---|---|---|
| Inputs | Widening inputs with d divisible by 16, nT divisible by 128 and 32 ≤ Q = nT/16 < 65536. | Whole laps. Even byte-to-doubleword expansion can encode Q nonzero sector numbers. |
| Result | Identical memory and ABI contract to Widen. | Specialize layout, never data. |
| Charge | Worst-case sustained independent-call cost, including control, all masks, writes and return. | A backlogged batch with the next operands ready. |

### Aligned widening function on AAPCS64

| Rule | Obligation | Reason |
|---|---|---|
| Arguments | X0 = p, X1 = n, X2 = d. No return value. Linux little-endian base PCS with SVE. | As for Widen, no alignment beyond the stated layout. |
| Projection | Account for 16-byte output sectors by inventory. Free stock consists of initial 128-bit vector register values. | A single intact direct store needs an available payload. |

Number sectors from one. Use the low byte of the sector number as the
first byte of the first source element and its high byte as the first
byte of the second. Widening preserves both bytes for every sign and
width. Start the vector registers at zero. Change each old destination
byte to disagree with its answer. This derives the inventory obligations
for one legal input per shape, not a special class of allowed inputs.

## Neoverse V3 / crucible-v1

Use the cast-v1 clock. In addition, retain the store form across
normalization. Charge m points for a load or vector result, w for
a write transfer, and e extra for an unpaired write. Two adjacent
sector writes of a single Q-register STP can each use the paired rate.
Two STRs cannot, even to the same addresses. No instruction,
including ST4, gets a rate below w per sector. Both halves still owe
the full structural costs and can start on different ticks. Charge
each payment at execution issue. A multi-result operation must pay
for each payload it makes available. A store that assembles a whole
sector without an intact vector source (e.g. interleaving, combining
two GPRs or a synthesized constant) pays a mint too, or is split into
multiple touches. This projection for other A64 instructions is an
assumption. In particular these are not assertions about ownership
of physical ports.

For a numerical example take m=3, w=6, e=1, r=16. The estimates
are hypotheses about mixed load/store streams. No identification of
power, current, actual counter state or a hardware control loop is
implied. Vary the tariff. A paired lap of eight sectors costs 8(m+w);
splitting k of its four pairs adds 2ke points. For a stream of paired
laps the target time per lap is max(4, 8(m+w)/r). The compiler is not
assumed to schedule the hardware according to this calendar.

## The aligned strip

Generate g = 1…8 consecutive runs of eight sectors per branch.
Require the number of runs Q/8 to be a multiple of g. An entry PTRUE
and seven lane offsets serve the whole call. Bias the count down by
one complete iteration before the loop. Each run reads from its own
source cursor, writes through the common destination base at four
pair offsets, then advances only the source. The largest STP offset
is 62 sectors. Advance the destination by 128g bytes once. Subtract
the iteration length from the count and repeat on carry. The final
underflow is intentional. Charge 10 + (13g + 3)Q/(8g) executed
instructions, including RET.

## Irregular quotas

For paired strips take T = 2(m+w), with 0 < m+w and m ≤ w.
Unpaired transfers never get a discount. In a nominal tick the
witness will issue at most two mints and two touches. For any
unbounded refill with increments in [0,T] and B=T−1, compare this
online policy against omniscient rivals with the same supply. The
policy needs no observation of future refill: crossing from V(i) to
V(i+1) is an opening precisely if the rounded opening count increases.

A release at a buys its first logical tick at ceil(V(a)/T) or later.
Allow one additional opening of rounding loss against the best
schedule of the same released prefix. With a simultaneous release
at zero there is no rounding loss. This excludes even rivals with
unbounded memory for minted payloads. It compares matched supply;
different code can induce different physical throttling.

The stepped refill is an experiment in time-varying capacity. Do not
infer a universal conserved rate from a sampled mean, or the time
of a phase change from the bucket. The constant model is a special
case, not a hypothesis that short bursts see constant supply.

## Strip rate and rigidity

The strip controller takes 4 logical ticks for each run, plus at most
nine ticks of fill and drain **once**, regardless of which lengths,
signs, widths and unrolls occur. In each 4-tick group issue the loads
in pairs at offsets 2…5 and their writes at 8…11. Control and
dispatch are independently placed. Retire in order 11 logical ticks
after dispatch: at most 10 retirements per wall tick and 110 entries
live. This bounds occupancy even during an arbitrarily long outage.
The service deadline covers completion; the last retirements may be
later. Drop the quotas and each call also admits the exact structural
period Q/2 with a single copy.

At constant refill r the exact sustained time per call is
Q(m+w)/r for 0 < r ≤ 2(m+w). Even an unbounded subsequence of
batch lengths with a better slope and a fixed additive term is
impossible. Quantify the near winners on the hard inputs. With W
touch payments, M mint payments and S singleton surcharges, the
excess points above Q(m+w) are exactly

    (W−Q)(w−m) + (W+M−2Q)m + Se.

Each term is nonnegative. A rival within K points of the minimum
refill spends at most K+B excess points over the **whole** batch.
In particular for 0 < m < w and e > 0, attaining the sustained
rate with bounded overhead permits only boundedly many extra
touches, excess touch-plus-mint payments and singles combined.
Within the strip family, choosing the largest legal g minimizes
the number of instructions executed among these time ties.

## The price of separate stores

Replace every STP by two STRs and retarget the branch. Same inputs,
ABI, normalized operations, dependency graph and structural period.
Call a competing stream solo when on each hard input its trace incurs
at least Q single surcharges. It need not use STRs. The split program
belongs to that class; any run in the class must pay Q(m+w+e).

Use exactly the paired bucket, including its original burst T−1.
With T′ = T+2e, let c > 0 divide both T′ and every cumulative refill.
A policy quantizing by T′ incurs a burst of at most T′−c: on any
window both the credited supply and the number of openings times T′
are multiples of c, and the latter is strictly below supply plus T′.
If T′−c ≤ T−1 the split program therefore fits the old bucket.
At constant rate r in (0,T] this proves the exact solo optimum
Q(m+w+e)/r whenever c divides r and meets the conditions above.
In particular c = 4 works for 3/6/1 at rate 16. This is a 10:9
time ratio at saturation under one clock. It is not a claim about
the ratio of any particular pair of hardware timings.

With these costs and r=16, for any n calls the paired completion d
beats every solo completion k in the sense
16d + nQ ≤ 16k + 179. Thus nQ > 179 suffices for strict separation.
The solo trace retires 10 + (17g + 3)Q/(8g) instructions. Both counts
exclude the caller's BL or BLR.

## Crucible protocol

Fix the price before drawing three more c9g.medium instances.
Target the worst factor across the host × function matrix. Hold
out the exact bodies, sign and width combinations, deployment,
and traces, not the existence of store fission or a 340 µs rhythm.
Those came from exploratory measurements.

* Twelve conversions, both forms, each g=1…8. Use the nearest
  multiple of 8g to 512 sectors. Alternate two aligned inputs with
  complementary bytes into one hot destination. Each answer has
  distinct sectors. Check both full answers and the destination guard
  before measurement. One warm-in of 81920 calls followed by 131072
  timed calls per window. Three shuffles of the matrix; each cell is
  a doublet visited ABBA or BAAB per shuffle. No syscalls inside a
  window. Pool all six windows per function per instance. No clipping
  or best-window selection. Keep the call loop: five instructions per
  call above the proved body, plus fixed entry and measurement costs.
* Require complete unmultiplexed cycle and instruction groups. Report
  instruction discrepancies above 0.02 per call, including harness
  reconciliation. Forecast gross user cycles per call with 9Q/16
  and 10Q/16. Gate at a worst two-sided factor of 1.20. A separate
  test predicts the split/paired ratio 10/9 to within a factor of
  1.04. Compare against parity and the exact ratio of dynamic
  instruction counts. Each ratio is a ratio of pooled cycle counts.
* For g=8 compare against the fastest Clang V3 of an ordinary and
  fixed-length aligned cast, include explicit NEON and SVE for
  Latin-1. Require 1.05× **both** cycles and wall per type per
  instance. Contrast general Widen and an adversarial pacing ladder.
  A pace wins if it beats full speed in both metrics. Probe scattering
  stores and non-temporal pairs as well.
* After the gross trials, measure alternating blocks of 32 calls to
  the Latin-1 pair, with a scalar chain every fourth pair. Four
  quarters: g=1,8,8,1. Reverse order in the second half. Separate
  halves by at least 50 ms of scalar work. Read the 1 GHz virtual
  counter between blocks; do not issue syscalls. Express durations
  relative to 8192 cycles at 3.3 GHz. For split, <1.09 is fast and
  ≥1.30 is slow. Ignore intermediate states in these classifications.
  A release edge has two slow blocks followed by two fast, engagement
  the reverse. Use the first new block start; reject four-row spans
  above 40 µs. Test concentration of release times modulo 340 µs by
  mean unit-vector length R ≥ 0.90, ≥100 edges. Compare to a fixed
  seed random selection of the same number of timestamps. Report
  the peak over ±250 ns, the phase shift across the gap and the
  fraction of engagements within 5 µs of +85 or +212.5 µs.
* Use split neighbors on both sides, excluding the measured block,
  to compare simultaneous store forms in the strong slow state and
  compare scalar markers across states. Forecast median split/paired
  elapsed ratios within a factor 1.04 of 10/9 and scalar medians
  within 0.5%. Require at least 100 eligible blocks per comparison.
  Entirely independent of the time certificate. No attribution of
  a periodic signal to a particular hardware or hypervisor mechanism.

## Effect margin

Compare a measured duration against any way of effecting the
required outputs. No matched refill or issue model is needed.
This tests sensitivity to a bandwidth assumption.

A receipt covers a transition when every changed byte whose final
value is not exempt lies in some paid patch. Price the required
positions so that each patch covers at most its cost in value.
Then the sum of the position prices bounds every receipt below.
Use common rescaling for fractions. Receipts compose by concatenation
even for adaptive machines with intermediate writes.

For Hammer, a unit patch can cover 16 contiguous bytes, starting
anywhere. Allow overlaps and free zeroing. Patches need not agree
with individual store instructions. Each call must produce its
answer before the next call, even when that answer will be
overwritten later. If the CPU combines work across the logical call
boundaries, the throughput premise must still count the logical
changes, or be weakened.

At the first byte of output sector j (0 ≤ j < 512), one input gives
(j+1) mod 256 and the other its bytewise complement. This is forced
by the source labels in the panel, for both signs and every lane size.
Adjacent calls switch every one of these bytes. Ignore the first call
in every measured window and ignore zero answers. On each remaining
call, 510 landmarks survive. No unit patch reaches two.

Pool six windows of 131072 calls. Grant the rival 2.08 logical
patches per user cycle instead of 2, 256 extra per window and all
other work free. A duration k must then satisfy

    25 × 510 × 6 × 131071 ≤ 52k + 25 × 6 × 256.

If the reference is at most 268 cycles/call across those windows,
its throughput cannot be beaten by more than 10% under that premise.
Conversely, a faster observation puts a lower bound on required
bandwidth or waivers. This is a margin calculation on existing
measurements. Apply only to functions with these output obligations,
not to fused callers free to eliminate intermediate results.

## Store bandwidth stress

Challenge the effect margin on three fresh c9g.medium instances.
Keep the 8192-byte hot destination and Hammer call loop. For each
arm pool six windows in shuffled tours. Use the same count and
warm-in on real widening, except for the slow DC ZVA control.
Record the Linux EL0 feature bits for SVE, SVE2, SME, MOPS and LS64.
The contract is ordinary process RAM, not special device memory.

* Fill: alternate nonzero bytes throughout, varying the ratio of
  vector to integer payloads. Include mixed STP Q and STP X, mixed
  STR Q and STP X, STNP, SVE and interleaving/structure stores,
  placement offsets and unroll factors. Forecast gross bandwidth
  ≤32.32 changed bytes per user cycle for every pooled arm.
* Widen: try the same hybrid on unsigned 32 → 64, using W loads for
  free zero extension of the integer paths. Test the 2.08 patch/cycle
  premise (plus the window burst). Compare to g=8 on the same launch.
  Try DC ZVA plus byte stores on unsigned 8 → 64 when enabled with
  64-byte lines. Predict at least 1.25× more cycles than g=8.
* Period: on the Latin-1 pair, add 0, 1, 2 or 6 consecutive 4096-add
  chains every two blocks. Predict later engagement in wall time as
  active time falls, and fewer distinct slow intervals. Use 340.002 µs
  from Hammer to locate phase. Report the modes in 5 µs bins. This
  is a diagnostic of state dependence, not another independent period
  estimate. Discard no trial on the basis of the outcome.

# Waiting for information

## Embargo

Consider q result cells, independently specifiable over N > 0
values each. Each must receive a delivery, w can be delivered per
tick, and data become visible at tick L. Number seats by tick then
lane. A deadline d admits the first dw seats. Price an early
catalogue by the total number of (cell, value) pairs registered
**before** the input is chosen. Before L a correct guess must use
a registered pair. Afterwards all values are available. Grant the
rival an oracle to select guesses and seats with full knowledge
of the answer. This is an explicit information resource, not
a prediction of the number of bits in a branch predictor.

The complete deadline/catalogue frontier in this relaxation is

    q ≤ dw,       catalogue ≥ N × max(0, q − w max(0, d−L)).

For each incomplete column choose a value outside it, simultaneously.
To save a late seat the rival must buy an entire column. Conversely
buy as many complete columns as required and use the last q seats,
putting the purchased columns first. This sharpness claim is for the
delivery game; a code cache or a decoder may not be able to supply
such guesses.

The game also prices pre-existing output values, partial or guessed
writes and silent paths. A concrete reduction must supply independent
answers that differ from the original cells. For a cell delivered by
pieces, charge it to a late piece if possible. Otherwise its assembled
answer must occur in its early catalogue. Repeated work or a wrong
guess cannot excuse missing a final value. A machine is free to have
many more possible trace prefixes than distinct early answers.

## Delayed service

A release gives a fresh independent input. Earlier calls need not
complete before the next release. A job is late with respect to
call i if its issue time is at least aᵢ + L, with aᵢ the release.
Charge the job's full fee on the selected resource to its call;
reservations can occur at issue or later. Suppose that on one
legal input stream, every completion of each call needs qᵢ > 0
units of this late work. The late-work claim must hold on the
same input stream for every prefix. Suppose further that these
reservations always precede the completion boundary by more than
H ticks, and at most w > 0 units fit per tick.

In release order, set F₀ = 0, Fᵢ = max(Fᵢ₋₁, waᵢ) + qᵢ.
Then delivery of every nonempty prefix i costs at least
ceil(Fᵢ/w) + L + H ticks from origin. The rival may schedule any
number of early jobs, reorder calls and know the future. A causal
calendar attaining these deadlines minimizes all of them together.

## Independent columns

For a widening conversion, group consecutive outputs into cells
holding a positive whole number of elements. There is a surjection
from legal inputs onto words of cell labels. A label is the rank
of the cell's original source bytes; take the low bytes of each
result element to recover the label. A cell covering b source
bytes has N = 256^b labels, even with sign extension. Initialize
the destination with 0x55. Every cell must change: its first
extension byte will be 0x00 or 0xff. The same before-image works
for the entire independent product of labels.

A transcript of early patch effects taking fewer than N values
gives an incomplete column at **every** cell: assemble its early
bytes under each transcript, then project. This also holds with
different transcripts at each cell. An advice bound of h bits
per cell suffices if h < 8b. This is a range bound on all early
selection channels together, not a bound on the number of
alternative schedules, predicted branches or gate choices.
Schedules and results not fixed by that transcript must pay for
late patches. The choice of stream can depend on the rival.

For uniform independent labels, the fraction of words on which any
column hits is ≤ catalogue/N. This counts inputs, not paths;
existence of a lucky path suffices. At a given hit, one can
overwrite its cell with any of N values and recover both the
word and the overwritten value using the catalogue address alone.
No independence of the guesses is required. The bound is an exact
finite-set inequality; use as a traffic frequency requires a
distributional assumption.

# Lathe

### AVX2 widening function

| Rule | Obligation | Reason |
|---|---|---|
| Inputs | Disjoint little-endian slices. Output 128t bytes, t ≥ 4, aligned to 32. Source aligned to its bytes per 32 output bytes. No padding or wrap. | Four sectors per lap. Aligned vector stores and no split loads. |
| Result | Write exact sign or zero extensions, from 8, 16 or 32 to strictly wider 16, 32 or 64 bits. Preserve the frame. | Same native integer promotions as on AAPCS64. |
| Charge | Minimize worst independent-call interval. Separately minimize worst prefix completion on fresh calls with bounded early advice. | Timing of a single call is not the reciprocal of a rate. |

### AVX2 widening function on System V AMD64

| Rule | Obligation | Reason |
|---|---|---|
| Arguments | RDI = source, RSI = count, RDX = destination. No return value. Keep both arrays disjoint from stack and return slot. | System V argument order. |
| Projection | Every changed 32-byte sector needs a store fee. For response times, early effects also obey the forecast rule. | Independent calls cannot share transfers; early information is a separate resource. |

The Widen result bytes, twelve conversions and permission rules
apply unchanged. Source starts on a multiple of the source bytes
needed to make 32 output bytes. Destination starts on a multiple of
32. Output is 128t bytes (t ≥ 4); Q = 4t destination sectors.
Arguments RDI, RSI, RDX contain the source, element count and
destination respectively. Return void via the ordinary System V
stack slot. Caller and callee use an AVX2-capable context. The common
register and frame observations apply, including the recovered PC and
stack pointer. The return slot and private stack are separate from
the caller byte map. No restrict-on-write rule for registers.

## Lathe witness

Read the linked bytes from the beginning of the function. Admit a
single straight-line body ending in JNZ rel8 to byte zero followed
by VZEROUPPER; RET. The counted loop tests the actual final ZF
each time, including the last. Decode the following forms, with low
eight YMM registers and zero or positive disp8 only:

* C4 E2 7D and opcode 20–25 or 30–35: VPMOVSX or VPMOVZX
  respectively. Width pairs in opcode order are byte→word,
  byte→dword, byte→qword, word→dword, word→qword, dword→qword.
  ModRM names the destination and RDI+displacement. Read exactly
  the source bytes for a 256-bit result and extend in lane order.
* C5 FD 7F VMOVDQA stores the named YMM to RDX+displacement.
  The full 32 bytes must be writable and 32-byte aligned.
* REX.W ADD imm8 to RDI, ADD imm32 (128) to RDX, and SUB imm8
  from RSI. Positive immediates; compute in 64 bits with ZF.

The decoder's vocabulary is for the witness alone. Four loads,
four stores, three arithmetic operations and a branch per turn.
The two-instruction epilogue clears the upper halves and returns.
No masked operations, padding, peels or overreads. Text and input
layout are independent. For timing, vector memory operands and their
displacements are charged by actual size.

## Zen 2 / lathe-v1

One core; warm code and L1 data, hot translations, conflict-free
aligned accesses, no fences, correct control predictions. Ticks are
model cycles. A call runs from release to completion of all jobs,
including the RET stack load and control transfer. The releasing
caller and consumption of buffered writes by another core are outside
the clock. Independent calls have separate state and may overlap.
Jobs are scheduled jointly. Never identify this deadline with a
serial call/return latency measured by a timer.

* Rename in order, at most five instructions, four vector instructions
  and 32 encoded bytes per tick. One tick, may issue the same tick.
  No extra fetch boundary, flag fusion or register move discounts.
* Issue out of order with producer completion edges, three integer
  operations, one branch, three addresses, two loads, one store and
  one expansion lane per tick. Vector-memory accesses pay per aligned
  32-byte sector touched. Even a partial store pays. Relative resource
  reservations are indivisible. A duration of h at t completes at t+h.
* VPMOV reserves a load and address at issue, then the expansion
  lane four ticks later. Its renamed result is usable after five
  ticks. VMOVDQA needs the result and pointer, reserves one store
  and address, and takes one tick. Arithmetic writes the named
  register and ZF in one tick. JNZ reads ZF. VZEROUPPER takes one
  vector rename and one clear operation on a separate lane, no wait
  on dead halves. RET consumes the stack pointer, load, address
  and branch, and takes five ticks.
* Jobs in other implementations may have arbitrary dependencies,
  alternatives and additional reservations. The exclusion proof
  permits arbitrary other computation including steering, alias
  checks, self-generated constants, saved registers and scratch
  space. A projection has to pay for every changed destination
  sector, not just the stores in a selected main loop. No conclusion
  about an instruction or device that can change two such sectors in
  one tick for one store fee.

Per turn at origin a, dispatch groups of 4, 4, 3 and 1 (3 on exit).
Start the four loads at a through a+3. Issue the arithmetic at a+2
and the branch at a+3. Issue stores at a+5 through a+8. On exit
issue VZEROUPPER at a+3 and RET at a+4. Start the next turn or
ready call at a+4. Each group independently purchases a segment
of a common reservation calendar. At the seam carry register
availability, not a fresh machine. This bounds dispatch-to-finish
age by eight and makes the five ticks of overhang explicit.

The rate certificate uses **only** the one-store rule on the
competing side. Visibility and steering assumptions in the
finite-deadline certificate below are additional. Neither
certificate asserts that every instruction takes this long on
silicon.

## The price of steering

Fix the public shape and history. Before new data can affect
delivery, allow any speculation. Suppose every early patch, its
selection and its address can be reconstructed given one of A
advice symbols. Limit each transcript to m distinct cells,
padding with arbitrary guesses up to m ≤ q if necessary. This
includes clairvoyant selection among transcripts, but not
clairvoyant selection of additional patches outside them. In
particular, the number of instructions, paths or bits of predictor
state need not be small. Only the range of distinguishable early
effects matters. With input-independent history, unbounded but
causal speculation needs no advice (A = 1) until a read returns.
Any path-dependent cancellation, steering or read finishing
earlier must be accounted for.

For one transcript and independent labels, counting strings with
at least k correct guesses gives the following bound. Write
B(N,0,0)=1, B(N,0,k+1)=0 and

    B(N,m+1,k) = B(N,m,max(0,k−1)) + (N−1) B(N,m,k).

The fraction on which **any** transcript hits k or more labels is
at most A B(N,m,k) / N^m. This charges only early seats, not the
length of the output. Equality is unnecessary for exclusion.
For one fixed guess remove its cell from the test on the remaining
cells. An injecting family of answers with that guess correct
expands by a factor N on forgetting the guessed value. There are
N−1 ways to miss. Union over advice choices last, without assuming
they are independent. For k = m a worst-case win requires at least
N^m transcripts. For k = 1 the stronger worst-case bound A ≥ N
follows by simultaneously avoiding every incomplete column.

## Finite deadline on lathe-v1

At release the caller reveals the shape; data are fresh. Define an
early prediction as the value assembled at a destination sector that
receives no write **issued** at or after release+5. Unchanged sectors
do not need predictions. Project a predicted sector onto the low
bytes of the widened elements. Allow a table of A possible
transcripts, each with m ≤ 5 guesses for distinct sectors (pad
with arbitrary labels). Slots from different transcripts cannot
be mixed. Require A > 0 and A < N = 256^b, where b is the source
bytes represented by one destination sector. The chooser can see
the entire answer. This is generous on selection but restricts
early data exposure. In particular a fast scalar load, incoming
registers or oracle branch choices can widen the range of early
effects. They are not exempt from this premise. Predicted transfers
still consume store bandwidth.

For causal policies, a sufficient condition is that all selection
and early effects through tick 4 are functions of the shape,
pre-release history, at most A distinct messages and completed
observations of the current input. If every read issues at or
after release and takes at least five ticks to reach this interface,
the messages alone distinguish the transcripts. This is a statement
about the model boundary. The two-buffer timing harness does not
initialize such a fresh call or test this response-time intercept.

Allow a rival to pick each new table after seeing all past data.
The adversary chooses the new input before scheduling and after
the table, avoiding all its predictions at once. A batch charges
every job of each projected call once on a common calendar. Calls
may not share a store fee or precompute an unreleased hidden input.
Any work outside the projected calls can only make their reservations
harder to fit. Every nonempty ordered prefix has exact worst deadline
F + 5, with F the delayed-service recurrence at width one and charges
Q. A single causal calendar achieves all these deadlines. For one
fresh call the deadline is release + Q + 5. Under uniform independent
input bytes the earlier steering bound applies to saving k ticks
relative to this deadline with 1 ≤ k ≤ 5.

These are three different claims: the sustained interval Q, the
deadline under a bound on advice, and the small fraction that can
beat the deadline even with advice. Only the first is free of
information-arrival premises. None gives an empirical latency
guarantee.

## An independently generated rival

Hold the destination extent at 8192 bytes. Keep the exact caller
contract, including both pointers, their alignment and permissions.
Allow specialization to the public count. The twelve fixed-size
Clang 23 Zen 2 functions start by clearing EAX (zeroing RAX and
setting ZF), then a 14-byte NOP. The loop begins at byte 16. Its
four extending reads and four aligned writes use RAX as index
(SIB scale in elements, RDI or RDX base). REX.W ADD imm8 advances
RAX and CMP imm32 sets ZF by equality against the fixed element
count. JNZ rel8 targets byte 16. Include VZEROUPPER and RET. Bind
this entire symbol, not the source text or a compiler version.

Extend the clock to these forms. A memory operand with SIB
takes one more encoded byte. Indexed stores take a load-capable
address port as well as a store slot (still only one address).
Count the NOP as one dispatch with 14 bytes and one tick of
execution. XOR EAX,EAX takes one arithmetic tick and is independent
of old RAX; CMP reads RAX and writes ZF in one arithmetic tick.
These prices do not assert that Clang's indexed store, NOP or
zero idiom necessarily take these resources on the processor.

For this code alone 256 expansions, 256 indexed stores and the
return consume 513 load-capable issues. At width two this costs
at least 256½ ticks **per call**, not 257. A two-call train can
attain this with one empty expansion slot and one empty indexed
store slot. Begin the calls 256 ticks apart, delaying the second
call's stores one extra tick. Schedule the first return in the
gap in the stores, and the second return in the gap in the
expansions. The two calls have different response times.
The extra work of handling the indexed address and return cannot
be inferred from the dynamic instruction count.

As a sensitivity test, erase just the indexed store's load-port
reservation. No other address, arithmetic, byte or order cost
changes. Reuse the first copy with its RET at last-turn tick 5.
Clang then attains the same interval as the general witness, and
wins the pairwise instruction tie-break. This counterfactual is a
different model. It does not assert a global instruction minimum.

## Lathe measurement contract

Ryzen 9 3900XT, one Slurm timing CPU, user cycles and instructions
in one pinned group. Report wall time separately. Two immutable
aligned sources alternate into the same 8192-byte aligned reusable
destination. Initialize both, check every byte before timing.
No observation about a cold start, a growing destination or the
+5 intercept. A 13-round calibration of 282 variants including
all certified bodies informed the design. Freeze the indexed
port experiment separately. Reruns on this machine are replicates,
not new CPUs.

Measure all twelve signed/unsigned width pairs, three runs,
27 shuffled rounds per run, 384 warm calls and 4096 timed calls
per cell with a trailing MFENCE. Include wrapper, branch, counter
and timing overhead. No subtractions. Take the per-round median
within each run for each quantity. Require unscaled counts and
no more than 2% excess or shortfall relative to the certified
instruction invoice plus wrapper. Report Lathe against Clang 23
at -O3, both x86-64 and znver2, both dynamic and with alignment
and length known. Do not call a speed win from a tie.

To identify the port rule, generate matched four-sector turns.
Use either base-only or base-plus-index stores, with the nonzero
index computed from the public element count. Introduce j = 0…4
extra independent scalar loads per turn. The structural prediction
for 8192 result bytes is 256 ticks for direct stores and
256 + 32j for indexed stores before the RET and one-off controls.
These are resource forecasts, not separate optimality proofs.
Score gross cycles against the 1.20× criterion for all 120 controls
and the 24 certified loops. Score indexed/base cycle ratios against
1 + j/8 and the separate-port alternative of 1. The primary
discriminator is j=4: require every ratio within 1.10× of 1.5.
Show all contrasts, including negative controls at j=0.

## Trace valuations

A move takes one cut of an execution to the next. It claims w
units of work and spends c units of funding, both nonnegative
integers. Cuts may contain execution history. Count rational units
by clearing denominators. The graph need not be finite, executable
or deterministic.

A valuation sees only an agreed summary of a cut. For every possible
move x → y it must satisfy

    w + Φ(summary y) ≤ c + Φ(summary x).

Thus cumulative funding plus initial reserve minus cumulative work
and current reserve never decreases. The reserve itself can rise
and fall. Require lower and upper bounds L(s), U(s) on the reserve
at each summary s. A uniform burst B uses [0,B].

Join moves whenever the summaries agree. Allow the empty path at
every summary. A valuation exists exactly when every such path
from s to t has

    total work + L(t) ≤ total funding + U(s).

A failure can require fictitious joins. It refutes the summary,
not necessarily the concrete bound. For a cost exclusion use
zero work on real edges, L = K at accepting cuts, U = 0 at starting
cuts and [0,K] elsewhere. With no information lost this asks
exactly that all successful executions cost at least K. The goal,
initial state and input may have to be carried through the trace.
No claim that the least feasible valuation is cheap to compute.

A charging argument can proceed through intermediate currencies.
Price algorithmic progress in units of machine events and price
the same events in time. Add reserves, cancelling the intermediate
accounts at each cut. For two valuations of the same currency one
may take either their pointwise minimum or maximum; no commitment
to one counter for the entire run is necessary.

## Memory needed by a proof

Consider a binary stream of openings. Let N(t) count the openings
strictly before tick t. Call the stream balanced at r/T, T > 0, if

    r t ≤ T N(t)
    T (N(b) − N(a)) < r (b − a) + T   for all a ≤ b.

Examples include quantized constant refill, N(t) = ceil(rt/T).
To certify a rate at most A/D, D > 0, give each cut an arbitrary
one of m colours, and each colour any nonnegative integer reserve:

    D × opening(t) + reserve(t+1) ≤ A + reserve(t).

The colouring need not be periodic or even causal. No separate
bound on the size of the reserve is imposed.

Such a proof exists exactly when [r/T,A/D] contains a fraction
h/k with 1 ≤ k ≤ m. Sufficiency admits an online proof: start
debt at zero; add k per opening, subtract h per tick and saturate
below at zero. The debt stays below k. Necessity concerns proofs
by local drift, not the complexity of hardware controllers.

For the actual opening streams in the paired and split calendars
of crucible-v1, r/T is 8/9 and 4/5 respectively. With at least one
colour but fewer than nine (five for split), no such proof can
improve on one opening every tick. Nine (five) suffice for the
exact rate. This concerns local accounting of the quantizer, not
all proofs of the kernel rate.

## Valuations of reusable work

Keep the inventory relaxation, including its permission to pay
for an intact payload with a second touch. Allow repeated target
values, partial changes and free stock. Fix a finite list of
distinct keys and their targets. Write C for the number of
incorrect keys. For each target value v, let n(v) count the
incorrect keys whose change to v is full and v is not in stock.
An inventory changing only these keys can finish with W touches
and M mints **or fewer** exactly when for every integer h ≥ 0

    C + Σᵥ min(h, n(v)) ≤ W + h M.

The right hand side uses the exchange rate h touches per mint.
Necessity also applies to projections onto just some of the
output keys. The test at h = 0 includes the compulsory writes.
Only h up to the largest multiplicity matters. One mint can pay
for every claim on a value. Without that mint each such claim
costs one extra touch. Buying the largest groups first realizes
the frontier at integer budgets; interpolation is unnecessary.

At each rate h the left hand side is the exact minimum remaining
bill in this relaxation. In a segment the stock can grow by the
minted values. New debt plus payment covers old debt, even with
partial progress, destructive updates or lost stock. Reading
the successive differences between rates h and h+1 recovers the
number of groups of size greater than h. Thus the number wrong
and this histogram suffice to price all rates, and any summary
exact for all rates must determine both. This characterizes
information for exact pricing, not the space to update the
summary online.

Consider six fresh changes. Multiplicities 3,1,1,1 and 2,2,1,1
both have four distinct targets. They agree at h = 0, 1 and
every h ≥ 3. With nine writes and one mint only
the first fits. The separating price is 2.

### The information cost of exact pricing

The size of a profile is the sum of its multiplicities. Zeroes
are allowed. Ignore the known intercept C. Any profile of size
at most b² admits an exact encoding of all its price cuts in 8b
bits. View the profile as a descending diagram of rows. Encode
the first b column heights and the first b row lengths; the
diagram cannot extend beyond the square in both directions at
once. For either decreasing sequence use the successive drops,
including the final drop to zero. The drop at position i (from
one) costs i per unit against the b² budget.

Conversely, put two rows at each i = 2,…,m+1. The pair is either
(i,i) or (i−1,i+1). The size is m(m+3) and there are 2m positive
rows. At price h only the bit at i = h can change the answer.
Thus the number of bits for the complete price curve grows as
the square root of profile size, even at fixed group count.

This is a static summary. In one pass over named claims, consider
q positions with a choices of label per position. A label is a pair
(position, choice). Append one probe label. Even the single price
h = 1 reveals whether the label appeared. Any exact streaming
summary before the probe therefore requires at least a^q states,
even if only this final answer is wanted. All of these memory
claims are about information, not the running time of an encoder.

## Transfer panel

Use the same AArch64 + SVE executable for a given panel on a
Graviton3, Graviton4 and Graviton5. Retain each launch. No fitting
to the held widening calls. The portable projection uses the
low 128 bits of a vector even when more are available. Measure
the scalable alternative at the actual vector length.

For calibration use 8192 bytes of hot output space, alternate two
sources, and guard both sides. Per row of eight possible 16-byte
sectors, vary the number of pairs loaded from zero to four and
the number of paired and unpaired writes independently subject
to space. Reuse row-zero data for missing loads. Exercise these
directions:

- z: predicated LD1D of two doublewords with the strip addressing.
- q: LDR Q instead, except for duplicate pure-store arms.
- t: eight TRN1/TRN2 permutations mixing bytes with a constant,
  with or without four LDR Qs.
- a: pure loads, pure stores and copy using the whole SVE vector
  from LD1D to ST1D. Here a row is eight vectors.

Use unrolls of 2, 4 and 8 rows, 27 shuffled rounds of 8192 calls
after 384 warmups per case. The cells include initial loads,
pointer updates, loop, call, return and wrapper. Record all means,
use the within-launch median of the means. No subtraction.
Instructions are an independent check of the direction tested.

For the mode calibration, keep the same setup and unroll
all 256 store pairs. Test fills and copies separately. Seed
the eight registers from the first row. Vary the number of
consecutive pairs broken into independent stores, the number
of interruptions, and the length of the uninterrupted tail.
Choose the depth below on these runs, not on the pattern test.
Model recovery in units of store work, not elapsed ticks.

## Braid

### Pattern function

| Rule | Obligation | Reason |
|---|---|---|
| Entry | One 32-byte pattern, one writable destination aligned to 16 bytes. Fixed public N ≥ 1. End at most 2^64. | Repeated independent hot calls. |
| Result | Write N copies of the pattern, starting at the destination. Preserve the rest of memory. | No assumptions about the old contents. |
| Charge | Sustained independent-call interval, including function entry and return. Pattern already in registers. | Price of filling packed tiles. |

### Pattern function on AAPCS64

| Rule | Obligation | Reason |
|---|---|---|
| Arguments | Linux little endian, base PCS. X0 = destination. Homogeneous aggregate of two 128-bit vectors in V0 and V1, no result. | Give the same inputs to every implementation. |
| Projection | Every changed 16-byte output sector pays at least one write. | Charge all output effects, whatever the operation. |
| Stores | Each STR Q pays one unpaired transfer, each STP Q two paired transfers. Retain order. | Distinguish the same amount of data written by different forms. |

### AArch64 / braid-v1

Start with the optimistic cast-v1 structural clock. Its widths
and latencies are hypotheses on each target. Each normalized
write takes one of two write slots. In addition carry an integer
state from 0 through 2H. A paired transfer resets it to 2H.
An unpaired transfer at positive state costs one **extra** write
slot and decrements the state by one. Other transfers and
nonstores leave it unchanged. Use program order to compute
charges, even if two issues are reordered. Keep all these
reservations at issue. Use the state after one traversal from
zero for a repeated trace. It is stationary. The register and
memory dependencies, dispatch, vector, address and write ledgers
must all fit the same calendar.

This is a model of contention, not an identified circuit. Allow
rivals arbitrary traces with the stated write accounting. They
may claim other write mechanisms at base price, arbitrary
computation and private names. They need not use this instruction
vocabulary or the same store forms. Their total write work alone
is enough for the universal bound. A rival must be a correct
function for all admissible inputs, including a case where every
sector differs. No claim for overlapping calls sharing results.

### Strip of stores

Straight-line code, one choice per 32 bytes: P is STP Q0,Q1
at X0 and S is STR Q0 then STR Q1 at offsets 0 and 16. Both
advance X0 by 32 using ADD. End with RET. One logical turn for
P or an unaffected S, two for an affected S. Charge every
choice and the return. For calls with a P, the steady interval is

    N + sum over cyclic S runs of min(run length, H).

All-S and all-P both take N. Within this family P throughout
uniquely minimizes executed instructions and is optimal in time
even against arbitrary accounted rivals.

### Braid experiment

Hold the entire pattern function out of training. Use N = 256
on c7g.medium, c8g.medium and c9g.medium, H = 16, 22 and 24
respectively. No speed or eligibility extrapolation from the
part names. Use three fresh launches per generation and a portable
AArch64 binary. Test all outputs and guards on each launch.
Measure 27 shuffled rounds of 8192 calls with 384 warm calls
per cell. Alternate complementary patterns on the same hot
destination. Score the median cycles per call including all
loop, payload reload, branch and return costs. No subtraction.
Report absolute errors against 1.20× and store-only stress errors
against 1.10×, including all misses. Require every instruction
invoice within 2%. The forecasts test duration, not the physical
necessity of the added charge.

The primary discriminator per generation is two functions
with identical histograms of every instruction window through
the specified length. Both start with r copies of S. Compare
a block of k repetitions of P S^r followed by all remaining S
with the same k occurrences of P spaced as evenly as possible
on the ring. Predict that the latter takes more than 1.44 times
as many cycles. This is the threshold for a contradiction to a
1.20× predictor on the window histograms, not a test against
programs that know the order of the windows.

| Instance | k | r | Window | Cycles: block / even |
|---|---:|---:|---:|---:|
| c7g.medium | 16 | 4 | 13 | 332 / 496 |
| c8g.medium | 11 | 5 | 16 | 328 / 498 |
| c9g.medium | 10 | 6 | 19 | 334 / 496 |

Report all 54 block/even contrasts, the pure anchors, and 51
dispersed masks permuted by a fixed sort key. Do not substitute
a different winning pair in the primary test.

### State required to price Braid

Allow a deterministic streaming accountant with m ≥ 1 internal
states, one transition per letter (P or S), an arbitrary starting
state, nonnegative rational edge prices and an arbitrary uniform
additive error B. Count all state used to choose a transition;
the accumulating score cannot itself be read as state. Across
all finite words demand

    exact cost ≤ α × estimate + B
    estimate   ≤ α × exact cost + B.

For rational α ≥ 1 this is possible exactly when

    α² (H+m) ≥ 2H+1.

The underlying comparison is to the mathematical charge for
arbitrary word length, not to measured calls or infinite hardware
addresses. In particular exact accounting, even allowing bounded
boundary error, takes H+1 states. A smaller accountant can use
a shorter recovery counter and inflate its prices. Necessity
must hold even for transitions unrelated to a counter.

### Finite Braid calendars

For a stream of independent functions, propagate the counter
between calls in input order, without recovering over idle gaps.
Each request carries its arrival time. The next service finish is
the maximum of the previous finish and the new arrival, plus the
word charge at the propagated state. Count one final tick of
drain after a nonempty stream (two ticks for a vector spill).
Beyond the steady interval compare deadlines on every prefix.
An alternative schedule of the same jobs may reorder issues
and know the entire stream. A different function may also use
single-tick scalar stores. The latter is owed no drain.

### Local instruction prices

Give a predictor the exact histograms of all consecutive
instruction windows of each length from 1 to k. Count overlapping
windows of complete 32-bit AArch64 instructions. Include ADD and
RET. Neither wrap nor pad. Predictors may be arbitrary functions
of this observation, including nonlinear functions.

For all finite pattern words and positive k, the threshold for
a factor α is α²(H + ⌊k/3⌋ + 1) ≥ 2H + 1. The sufficient direction
needs no additive tolerance; necessity allows a uniform one.
As with state count, this concerns approximation of the abstract
price on unbounded words. For a specific pair of measured functions
with identical observations the relevant rejection threshold is
a measured cycle ratio strictly greater than α², with no additive
tolerance.

### Order and price diagrams

Each P opens a row; its length is the number of S cells before
the next P around the ring. If there is no P, use the empty
diagram. Cut each row at height H and sum: this is the premium
over one tick per cell. The same diagram, with one row per
label, prices repeated claims in the output inventory. Row names
never enter either price.

Consider a pattern with a positive number a of P cells and b
of S. Over all orderings the attainable premiums at depth H
are precisely the integers from min(b,H) to min(b,aH).
More strongly fix K ≤ H and b = aK + R. Take a pattern starting
with P in which every P is followed by at least K copies of S.
Even fixing all instruction histograms through width 3K+2 for
that pattern, the attainable premiums are exactly

    aK + [min(R,H−K), min(R,a(H−K))].

There are no fractional relaxations in these intervals.

For retrospective pricing at *all* depths, give the recipient
the local histograms for free. The residual mass is the total
number of S cells beyond layer ⌊k/3⌋ of the diagram, zero for
an all-S stream. Charge bits for any additional per-word
summary needed to recover every price. This is a static
description length, not the working memory of an encoder.

## Falx

### Full-vector widening function

| Rule | Obligation | Reason |
|---|---|---|
| Inputs | Same integer slice as Widen. Fix the width V = VL/128 in 1…16 and group g in {1,2,4,8}. Require 16-byte destination alignment and a positive integer number of groups of 8gV output sectors. | One binary for every width. No partial vector. |
| Result | Same bytewise extension and frame as Widen, any source and old output. | The same call with a restricted shape. |
| Charge | Independent hot calls, entry through return, all output touched in the worst case. | Width changes the group size and available instructions, not the task. |

### Full-vector widening function on AAPCS64

| Rule | Obligation | Reason |
|---|---|---|
| Arguments | X0 source, X1 element count, X2 destination. SVE enabled and vector length fixed over a call. | Base PCS. All registers wider than their protected parts remain available. |
| Projection | Every changed aligned 16-byte sector requires a charged write. A full contiguous vector store pays for V sectors. | Rivals may use arbitrary instructions and unbounded private names. |

### Full vector vocabulary

PTRUE P0 with all lanes, CNT{H,W,D} X3 counting all lanes times
eight, LSL by log₂(g) when g > 1. Contiguous extending loads
(zero or signed) into Z0…Z7 with P0/Z. Contiguous stores of
Z0…Z7 at the result width using P0. An immediate i from 0 to 7
advances by i times the **in-memory** size of the vector. ADDVL
moves each pointer by a whole number of architectural vectors:
8 × source bytes / result bytes for input, 8 for output. Repeat
that row g times. SUBS X1,X1,X3 and B.NE test the remaining
elements. RET via X30. Count all executions, not just taken branches.

### AArch64 / falx-v1

Use the cast-v1 port capacities. Factor V = D × U: one write
slot carries U sectors. Dispatch each vector memory instruction
once. Reserve its ordinary issue draw (wide load or vector spill)
for D consecutive ticks. The first piece has the ordinary latency;
finish D−1 ticks later. The whole register is then ready. Treat
predicate setup as a predicate instruction, count and arithmetic
as integer instructions, return as a branch. A ribbon is a
reservation, not an assertion that a specific processor splits
its registers. Rivals may use other routes subject to accounting
for changed sectors. The lower bound imposes no instruction
vocabulary. Compare the interval Q/(2U) for Q output sectors.
Use U=1 for prediction on all three hosts. A larger U is a
different machine, not a different score of these measurements.

### Three-generation transfer

Keep one executable throughout this experiment. Generate three
fresh launches per host in the transfer panel. Use 27 shuffled
rounds, 8192 warm calls and 16,384 measured calls per function,
complementing sources and checking complete output plus guards.
Use medians of cycles and wall time, with no subtraction.
Check every forecast arm's instruction count within 2% per round.

1. Transfer the frozen Crucible prices 9Q/16 paired and 10Q/16
   split, all twelve conversions times g = 1…8, unchanged to
   all three hosts. Also score Q/2 separately for Falx at each
   of the four group sizes. Score each at 1.20×. Repeat the 1.04×
   matched-ratio test on the Crucible pairs. These are attempted
   transfers, not identities of different processors.
2. Independently predict all 240 cells from the matched LD1D
   calibration median in cycles, scaled by Q/512. Use z440, z404
   and a404 for paired, split and full width. Pick nearest g in
   {2,4,8}, preferring the larger in a tie. Report 1.20× misses
   and the paired/split contrast at 1.04×. Do not fit to any
   widening value in this test.
3. For g=8 predict that full SVE beats the paired strip by
   at least 10% on c7g, and the reverse on c8g and c9g, in cycles
   and elapsed time. Check per type per launch. Contrast each with
   Clang's generic and exact-size loops and the Widen kernel.
   Store all losses. A choice among kernels after these results
   requires a fresh caller test.

The c9g low-width strips have earlier measurements.
Only the c7g/c8g ports and all full-vector candidates are unseen.

### Graviton3 crossing and capacity test

Follow-up to the transfer panel. The aligned widening results
suggest a particular explanation. Price 8 KiB of output at 256
ticks for full vectors, 384 for pairs of low halves, 512 for
separate low halves. Add one tick per extending load whose nominal
full-vector footprint straddles a 64-byte line. Count a suppressed
lane for timing only, never for architectural access. These are
empirical forecasts for the tested bodies, not additional rules
of falx-v1.

Use three fresh c7g.medium launches. Keep the transfer protocol,
with 4096 warm and 8192 timed calls. For every conversion vary the
source over all naturally aligned offsets in the first 16 bytes.
Include offset zero as a control. Also isolate one offset mod 64
across eight repeated lines, unsigned byte to halfword, at full
width and paired low halves. Here every nominal footprint is 16
bytes; the step is predicted at offset 49, even at half width.
Score the streaming and fixed-offset panels separately at 1.04×
and 1.20×. Show the transitions; do not tune on these launches.

Attack the capacity separately with 6144 bytes of output, changing
vector/scalar proportions, grouping, order and destination skew.
Use a repeating 64-bit fill and real unsigned 32-to-64 widening.
Include integer-only and full-width-only arms. Flag any gross
cycle median below 192 on any launch. All generated instruction
counts include the five-instruction caller allowance. Check within
2% per round. Keep successful counterexamples and unsuccessful
attempts.

# UTF-8 validity

Given a finite byte string, return 1 iff it belongs to the following
language (RFC 3629 §4), else 0. Numbers are hexadecimal bytes. Juxtaposition
concatenates and star admits any finite repetition, including none.

    T      = 80–BF
    scalar = 00–7F | C2–DF T
           | E0 A0–BF T | E1–EC T T | ED 80–9F T | EE–EF T T
           | F0 90–BF T T | F1–F3 T T T | F4 80–8F T T
    valid  = scalar*

The caller may borrow precisely the original slice as a string on success.
Failure conveys no position. Accept NUL, BOM and noncharacters. There is
no alignment, padding, character-boundary or prior-validity promise.

Use the System V AMD64 slice contract (RDI base, RSI size, RAX result)
with ordinary return, immutable input and disjoint 128-byte red zone.
All lengths, including zero. No architected data access beyond the slice
except to private scratch, the link and declared constants. The AVX2
entry requires usable AVX2 including OS support. Dispatch is the caller's
responsibility.

## Local predicates

A history at a cut gives symbols by distance to the left, starting at
index zero for the immediate predecessor. Pushing a symbol shifts this
history. A local test inspects the history and current symbol. Passing a
string requires every test to pass, in the history at its own cut.
Completion is a separate predicate on the final history. Chunk boundaries
neither reset the history nor require completion.

For UTF-8, start with zeros. For three predecessors c,b,a (most recent a)
and current x, use:

* If b ≥ E0 or c ≥ F0, both a and x must be T.
* Otherwise, for a < C0, x must not be T.
* Otherwise a,x must start a multibyte scalar from the grammar.

Require final a < C0, b < E0 and c < F0. This recognizer must be
proved equivalent to the grammar. Its intermediate states, tests,
alphabet partition and traversal order are not rival obligations.

## Bit-vector obligations

A local circuit returns a byte per window, zero exactly on passing
windows. Different nonzero values are indistinguishable at this boundary.
In the lookup circuit, intersect three masks indexed by the high and
low nibbles of a and the high nibble of x. Bit zero tags adjacent
tails. Subtract one modulo 256 if max(ceil((FF+b)/2),c) > EF
(hex, unsigned). The first argument is always at least 80, so a
signed byte comparison against EF gives the same decision.
OR-reduce errors. Check completion separately.

A solver may discharge finite circuit obligations. The reduction from
the specification to the exact finite query must be a Lean theorem.
For the LRAT route the additional assumption is native evaluation of
the pinned Lean verifier on that query and certificate. The reduction
and checker soundness proofs must not use native evaluation. Do not
extend this exception to arbitrary computations or solver exit status.

## Overlapping regions

A region certifies the tests at the positions it covers. Its left
context is the true history at its origin, even when it overlaps the
preceding region. Union these certificates, not the number of lanes
examined. A suffix of padding symbols is harmless when a padding test
passes exactly at complete cuts and pushing it preserves completion.

The AVX2 validator uses 64-byte regions. For lengths below 128, copy
the input to the start of a zeroed private 128-byte buffer. Otherwise
use the input directly. Check the first 64 bytes, then step forward
by 64, clamping the final region's start to 64 bytes before the end.
The first vector supplies zeros to its left. All subsequent vectors
read their own predecessors. The last vector supplies the three
bytes for the completion test. The algorithm checks every region,
irrespective of errors. No prefix is promised valid.

## Packed bytes

Index YMM bytes 0 to 31, least significant first. A permutation of
128-bit halves selects either half of either operand for each result
half, or zeros it (VPERM2I128 bits 3 and 7). VPALIGNR shifts the
concatenation of two halves, second operand low, by an immediate
number of bytes, separately for the two lanes. VPSRLW shifts each
little-endian 16-bit word right with zero fill, not each byte.
VPAVGB takes floor((x+y+1)/2) per byte with no intermediate
overflow. VPSHUFB selects within a half by the low nibble of its control or
returns zero for a set control bit 7. VPSUBUSB computes max(0,x−y)
per unsigned byte. VPMAXUB takes the unsigned byte maximum.
VPCMPGTB returns FF when the first signed byte exceeds the second,
00 otherwise. VPADDB wraps at 256. Vectors implement AND, OR and XOR bitwise.
VPTEST v,v reports zero iff all 256 bits are clear. For completion,
subtract FF in lanes 0–28 and EF, DF, BF in lanes 29–31 from the
last vector with unsigned saturation. Include these differences in
the error reduction.

## AVX2 witness: accelerando_utf8

The image comprises 256 bytes of read-only data immediately preceding
the symbol and the symbol through RET. Align the data to 64 bytes.
Resolve RIP-relative operands from the end of the instruction.
PREFETCHT0 hints name in-bounds input or private bytes; architecturally
they do not return bytes or alter the answer. For effective lengths
at least 1600 issue hints at offsets 0 through 1536 in steps of 64.
In the main loop hint 1536 bytes ahead while a full region remains
there, then at the current region. Hints need not succeed.

Use 64-bit addresses without wrap. REP MOVSB with DF clear copies
exactly RCX bytes in order from RSI to RDI, advances both by the
count and clears RCX; require disjoint ranges. A zero count accesses
nothing. Model carry and zero only where used. CMP and SUB set them
from the unsigned operands (below, equal). A is neither below nor
equal, B is below, AE is not below. CMOV keeps the old destination
if false. SETE replaces only the low byte. VZEROUPPER clears the high
128 bits of YMM0–15. Include ordinary return and link consumption.

The encoding and semantics of the instruction forms used here must
correspond to the target; neither the proof nor an independent
disassembly constitutes a formalization of the entire ISA.

## AVX2 ASCII prefix: accelerando_utf8_auto

A second entry in the same image accepts exactly the same language and
calling convention. For inputs of at least 512 bytes, OR-reduce
16 vectors in each full 512-byte window and test the sign bits.
VPMOVMSKB packs one high bit per byte in lane order, lane zero low,
and zero-extends the 32-bit result. JE consumes ZF.

On a nonzero mask transfer to the general entry with the current
pointer and remaining length. It returns directly to the original
caller. On zero, accept if the window exhausted the slice. Otherwise
advance 512 bytes or to 512 bytes before the end, whichever comes
first. This can recheck an ASCII prefix. No unread non-ASCII suffix
may be dropped. No stack adjustment or additional link at transfer.

For 32–511 bytes, check for ASCII from both ends. Probe the first
and last 32 bytes; if both pass, repeat on any uncovered interval.
When fewer than 64 bytes remain uncovered, the two probes may
overlap each other or already checked bytes. Neither may extend
outside the original slice. Accept if all probes pass.

On a high byte in this smaller scan, validate the entire slice. At
35–127 bytes, start with a 32-byte region and repeat in steps of 32,
clamping the final region to end at the last byte. The clamped window
starts at offset at least three, so its predecessors exist. Else use
the general entry. Transfer there directly below 32 bytes.

## Rust validation

On Linux x86-64 with usable AVX2, test slices of at least 32 bytes
with the automatic entry. The dense variant uses the general entry
from 128 bytes and the two-front variant from 32768 bytes. Keep
the original single-front dispatcher as a baseline. All three
entries handle every slice and return exactly the same boolean. Else delegate to the standard library. For slices below 32
bytes, accept ASCII directly and use standard UTF-8 validation on a
high bit. The first forward test used only standard UTF-8 validation
for these small fields. Without the std
feature use AVX2 only when it is a target feature.

On success borrow the original bytes without changing them or their
lifetime. On failure the basic interface reports a unit error. For
detailed errors return the standard library result on the original
bytes, including valid_up_to and error_len. Neither dispatch nor
error recovery is part of the assembly time bound.

# Fresh service with finite concurrency

A pool has H > 0 channels. A fill occupies one channel continuously for
L > 0 ticks; a fill starting at t delivers at t+L. No two fills may
occupy the same channel on the same tick. Finish all work by the
deadline. The service unit is a distinct key, not an operand: coalesce
repeated observations freely within a call. Fresh calls have disjoint
keys even when they reuse a virtual address. All initial slots are
empty. Cached keys, aliases and initial advice require separate accounting.

A demand must wait for a fill of its key. For an explicit request
certificate, issue a matching request no later than the fill starts.
An optimistic rival may instead arrange its requests in advance,
in any order. Extra unneeded requests need not initiate transfers.
The core pays for every executed instruction, including unused hints.

The pool contributes a lower bound by occupation, not a postulated
number of cycles per call. For any suffix starting at a, number each fill by its channel
and floor((start−a)/L). These pairs are distinct, so there are at
most H·floor((D−a)/L) such fills. For Q essential keys the deadline D
must satisfy Q·L ≤ D·H. A repeated workload with q fresh essential
keys per call has sustained interval at least q·L/H, including
nonperiodic schedules. This inequality alone does not establish
attainment: the issuing core, the requesting instructions, delivery
and all deadlines must have a joint schedule.

For a base schedule with one launch every g > 0 ticks, use channels
in rotation. When g·H ≤ L, map the base tick t to floor(t·L/(g·H)).
This stretches time, with launches on the same channel separated by
exactly L ticks. Only apply this change of time to instantaneous core
reservations or justify the resulting relative reservations separately.
It never reduces true dependency distances. A fixed additive fill or
drain cost is paid once per batch, not once per item.

A sufficient local check for the rival relaxation uses the machine
interface above. On each execution trace, a cell is exposed if an event
can read it before the first write to it. For an imprecise event label,
take the union over its permitted footprints. For each exposed cell,
require either an input-independent initial value or a paid key whose
observation determines that value. Neither the order of first touches,
the number of rereads nor the order of answering calls is fixed.
On a correct implementation the same choices and writes then replay
on any input agreeing on the paid keys.

## Irregular fresh batches

Number the calls in release order, starting at 0. Call i arrives at
wall tick r[i] with w[i] fresh essential keys. It brings no information
before release. Vary its data independently of all other calls.
Competitors may combine calls: the answers must be determined by the
observations on this execution. In particular, changing only one
unobserved key cannot force a different answer.

Measure the backlog in channel-ticks. Set F[0] = 0 and

    F[i+1] = max(F[i], r[i]·H) + w[i]·L.

Any completion tick D for the first n calls satisfies D·H ≥ F[n].
At the last restart of this recurrence all subsequent work fits in
the remaining channel-time rectangle. This is a lower bound even
for arbitrary execution order and a perfect request predictor.

A reservation is a contiguous interval of launch indices. Index j
opens at floor(j·L/H). On receiving a call, take the next free index
if it has not passed. Otherwise wait until both a drain interval of
δ indices beyond the last reservation and the release tick have passed.
There is no drain before the first call. Reserve w[i] indices. Thus
the reservation decision never depends on later calls. An idle restart
costs at most δ extra indices plus rounding **relative to the new
release**, not an accumulating debt. A realization that finishes
within a fixed lag of its last reservation has constant additive regret
against F on every finite prefix.

### Fresh UTF-8 batches

Each release brings an independent System V slice call. The trace runs
from entry through return. For the fresh clock, align inputs to 64
bytes and measure lengths in whole 64-byte lines. At release only the
input lines are fresh. Code, constants, address translations and links
are hot. There is no input alias, external summary, value prediction
channel or persistent input cache across calls.

Use key (i,j) for offset j lines from the base of call i. A transfer
reveals all 64 bytes; keys remain available within the call. Permit
arbitrary valid and invalid inputs. On a batch of valid strings,
altering one byte to FF leaves the releases, lengths, registers and
all other input lines fixed. Every key is therefore essential even
if the implementation fuses calls or reads them out of order. Never
condition correctness on the strings being valid.

## Weir: joint core and fill clock

Use optimistic out-of-order issue with perfect control prediction,
register renaming and no speculative replays. Each context has its
own register state, including flags. They share all capacities.
A tick is a model cycle. A job starting at t with duration d completes
at t+d. Reservations below occupy the issue tick. Complete *all* jobs,
including return, by the deadline.

The core accepts finite job graphs with ordered rename and true
producer-completion edges. An input load has a dependency on each
line it touches, not merely the start address. Wait for the entire
fill before L1 issue. Count a line once for fresh service; pay for
every operand at the core. A request issued at t may initiate a
transfer from t+1. Queue requests, merge duplicates, and retain fills
through last use. A certificate with explicit requests must exhibit
one for every transfer. Free prefetch in the rival relaxation can
only help an opponent. No implicit requirement that other programs
decode through the witness adapter.

### Zen 2 / weir-v1

* Rename in program order, up to five instructions, four vector
  instructions and 32 encoded bytes per tick. Rename takes one tick;
  issue can start in the same tick. No alignment, fusion, elimination
  or zero-idiom discounts.
* Three integer operations, one branch, three addresses and two loads
  per tick. Integer operations take one tick. A conditional move
  reads both data alternatives and flags. A conditional branch reads
  flags and takes one tick. A hint uses one address for one tick.
  RET reads the stack pointer, takes one load, address and branch
  and completes after five ticks.
* A 32-byte load takes one address and load per 64-byte line touched,
  simultaneously. Five ticks to data, plus two if split. A memory
  ALU operation decomposes into that load followed by a dependent
  register operation. Charge rename once. RIP literals are hot aligned
  loads. This VEX adapter covers the read-only path only.
* Four vector executions per tick. Of these at most two are shifts,
  shuffles, aligns, cross-lane permutes, averages or saturated subtracts
  combined. Vector arithmetic takes one tick except VPERM2I128 and
  VPTEST or VPMOVMSKB (three). Count VPMOVMSKB as packed.
  VZEROUPPER uses a separate clear slot and takes
  one tick. Preserve SETE's dependency on the old register. Use one
  renamed condition name for CF and ZF.

These are idealized constraints for a scheduling problem. In particular,
a simultaneous split, clustered vector issue and the acquisition
channels are modeling choices, not CPU specifications.

### Finite retirement

Count one reorder entry per renamed instruction. If an instruction
splits into several execution jobs, admit all its pieces on the same
rename tick. Give them one common retirement time and slot. Retire in
program order within each context; all pieces must have finished.
A slot can be reused on the tick of retirement.

An optional strengthening of weir-v1 allows at most 150 live entries
and five retirements per wall tick across the two contexts combined.
Complete retirement within the original deadline. Use the fifteenth
local opening after rename, including when successive openings are
many wall ticks apart. Elapsed wall time by itself does not count
entries.

## Admission by retiming

Verify a finite tile with a register availability bound at its seam.
The tile may use port slots several periods after dispatch. Charge
these modulo the period, and require the exit availability to fit
the next copy's entry bound. Repeating the tile any number of times
pays for just one final drain. Concatenate drained strips freely.
The age of a job on this local clock is the completion time less the
rename time. A wall-clock stall need not preserve that age in ticks.

A local calendar maps each strip tick to a strictly increasing base
tick. A call reserves q launch positions; the next consecutive call
starts g·q base ticks later. The first call can still be active for
a lag. During that overlap, keep a hole for the next opening, and
allow starts of the successor only inside that hole. Otherwise wait
for a full drain. Require q·g at least the lag so that at most two
contexts overlap. All other starts of distinct calls are disjoint.

On the base calendar, reserve key j at offset a+g·j for H·g ticks.
Require every actual demand to wait for delivery, a prior actual
request for every launch, and a corresponding demand for each key.
Derive this record by pairing the input actions of the lowered trace
with the start times of the corresponding jobs. Stretch **all** core
and channel starts together. Finish the last call within the same lag
of the final reservation boundary.

### AVX2 UTF-8 saturation

Use whole-line calls of q ≥ 80 lines (5 KiB), H ≤ 16 channels and
L ≥ 9H. Book 9 base ticks per line, with 200 ticks of final lag and
a restart drain of 23 indices. The first fill starts at offset 8.

The strip begins with the opening checks, then issues the first
25 requests one per tick from tick 4. Begin the first data block at
32. The recurring block for line i ≥ 1 begins at 48+8i, with the
last execution completing by 12 ticks after the final period. The
return sequence starts at 60+8q. End by strip tick 80+8q. The
strip's maximum age is 15. Map strip tick t to this base offset:

    t                                             if t < 32
    t+168 + min((t−48) div 8, q−80)
          + 32·[t ≥ 48+8(q−17)]                   otherwise

Subtraction saturates at zero. This leaves [9q,9q+32) for the
following prologue. No prologue or drain vanishes from the work.

### First hardware test: weir-v1

Before using any validator result as evidence for service parameters,
measure native pinned user cycles for random pointer chains in 128 MiB.
Use HUGEPAGE advice, record actual backing, and repeat with NOHUGEPAGE
as a sensitivity control. Each independent chain follows a disjoint
arc of a single random cycle. Take medians over 11 shuffled rounds.
Estimate L by rounding the one-chain cycles per line. Estimate H by
rounding L divided by the smallest median cycles per line among
1, 2, 4, 8, 12, 16, 20, 24, 28, 32, 40, 48 and 64 chains. These are
effective parameters, not measured buffer counts.

Freeze before scoring fresh sequential readers. In particular, compare
L/H to the best median cycles per line of readers which touch every
line. A materially faster reader refutes the pool as a physical floor;
also score the 1.20× multiplicative target separately. Test the
equal-latency assumption against short batches. Compare the published
strip to the same validators with digital and vector baselines, both
hot and on fresh passes; do not silently replace a failed estimate.

The first run of this fit gives L=457, H=16 (28.5625 cycles per
line) with large-page advice and L=560, H=16 (35) with ordinary
pages. For sequential testing, randomize controls in each of 15
passes over 128 MiB with each page policy. Include a scan of one
word per line, a full XOR, independent substreams, bounded T0 and
NTA leads, and a library byte search for an absent byte. Check each
against the expected reduction. Report the fastest median, not the
median over implementations. These readers do not validate UTF-8.

Also record the shortest full-line median (omit the word tap)
as an independent *estimate* of sequential service interval, with
no scale correction. Use it unchanged for a later validator test on
other allocations. Do not call this an independent validation of
a physical speed limit. Preserve both the random and sequential cuts.

For the short test, use the same fitted H and L and compare the fill-only
minimum ceil(q/H)·L with a full XOR on q flushed lines. Test consecutive
lines in a single page and scattered lines as separate populations.
Addresses are known, translations primed. Shuffle shapes and counts in
101 rounds per page policy. Include the reader, reduction, user-side
counter and clock overhead in the measured median. Record the zero-line
control but do not subtract it. A faster median than the charge is a
counterexample to the fitted floor; a slower one need not indicate a
violation. This is a probe of the service premise alone.

### Integral service law

Order an arbitrary finite list of unit requests by release time.
They may have equal releases. When considering the fill subsystem
alone, D is attainable iff every suffix from index i contains at most
H·floor((D−r[i])/L) requests, with subtraction saturated at zero.
A common release requires exactly ceil(n/H) whole latencies for n
fills. The same causal list scheduler is optimal for every prefix:
use channel i mod H at max(r[i], completion[i−H]), taking missing
completions as zero. This law does not remove core constraints.

## Causal reservation machine

Start empty at tick zero. At the beginning of tick t reveal just the
new call lengths in release order. Each release supplies an independent
call context; the controller names lines by offset. Retain the history
of (release tick, length) pairs with stable, consecutive indices.
There is no end-of-stream marker, horizon, data observation or future
arrival forecast. Treat scheduling logic and its storage as free.

At each arrival assign its launch interval by the restart rule and
commit the resulting calendar. At each tick start exactly the core
jobs and channel fills due, including their selected routes and lanes.
This is a timed policy, not a demand-driven wakeup approximation.
Earlier commitments never change. Resource conflicts remain illegal across
contexts. Finish after all reservations and jobs complete;
there is no fee for ticks after completion.

For the read-only AVX2 path the entire instruction sequence, relative
line addresses and hint clamp decisions follow from the length.
Use the verified strip indexed by that length. No observed byte selects
a job, and the supplied base does not affect the timing for aligned
slices. The proof must account for all executions on each legal layout.
The clock assumes exact operation durations, reliable request retention
and the stated branch predictions; the controller does not predict
register values or repair wrong schedules.

For n equal-length calls ready at zero, the AVX2 policy satisfies

    n·q·L ≤ H·D ≤ n·q·L + floor(200·L/9).

Thus a single eligible call of at least 223 lines has at most 1.10
times the optimal deadline under this clock, and no alternative can
improve its *modeled* throughput by more than a factor of 1.10.
Use at least 80 lines per call for the sustained equality. These
claims range over arbitrary byte contents in worst case. On a valid
batch alone the same lower bound holds without taking the worst case.

In serial use, begin each call at the later of release and the previous
deadline. Run its single-call plan on an empty machine with local time
zero, drain all queues and retire before the next. These profiles charge
the complete callee, with no caller work between calls. Against even a
rival allowed to fuse every call, the excess over its deadline in
channel-ticks is bounded by n·floor(200·L/9). For any positive integer k,
if the average length is at least 200·k/9 lines (and every call is
eligible), the serial deadline is at most (1+1/k) times the rival's.

## Width of a stencil factorization

Consider three independent lookups indexed by the high and low nibbles
of a and the high nibble of x. AND their outputs coordinatewise.
Allow an arbitrary comparison target depending on b and c. Require
equality with that target iff the UTF-8 test accepts, on *every*
four-byte window, including unreachable ones. Measure output width
in bits. This question is about the representation, not the clock.

Each bit's support is a Cartesian box. A plane containing two points
contains every coordinatewise mixture of them. Planes set on the
ordinary (b=c=0) target cannot distinguish any sampled points if
every coordinate projects from accepted windows. Delete those planes.
Separate the remaining samples into groups whose cross-group mixtures
include an accepted point. No remaining plane serves two groups.

If group i has m[i] distinguishable configurations, including silence,
the product of m[i] is at most 2^width. Indeed, form a synthetic word
by ORing one configuration per group. Every choice is recoverable
because the groups use disjoint coordinates. The synthetic words need
not be realized by individual machine inputs.

## Occupancy beyond a tile boundary

A transition emits nonnegative reservations indexed by resource and
relative tick. Advance the start by its pitch; a reservation may fall
after arbitrarily many later starts. Any composable finite word may
start on an empty machine. Require the sum of all translated reservations
not to exceed the time-independent capacity at any resource and tick.

At each control state keep a vector P(resource, offset): an upper bound
on the work left by the past. For each edge s → u of pitch n with
charge C at relative tick t, check, separately for every resource,

    P[s,t] + C[t] ≤ capacity        when t < n
    P[s,t] + C[t] ≤ P[u,t−n]        otherwise.

Require 0 ≤ P ≤ capacity. These local inequalities are necessary and
sufficient for every word to fit. The least solution is the maximum
possible past charge at each coordinate; the maxima need not coexist
on one path. Control states need not remember any further history for
this resource check. Dependencies and effects still require separate
checks. For fixed pitches, offsets and routing choices this formulation
uses linear inequalities. A solver proposal does not constitute a proof.

## Hot UTF-8 on ASCII

Use the Zen 2 weir-v1 core. Entries are independent, ready at zero.
Give each its own arguments and unknown return word. Input and link
are L1 hits without free value prediction. Keep the whole UTF-8
function contract, including on malformed and non-ASCII strings.
Score the executions on ASCII inputs of 512·m bytes for positive m,
starting on 32-byte boundaries. Include setup, cleanup and return.
Allow overlap between independent callees under the shared core budget.

One load slot can reveal up to 32 arbitrary byte observations from one
context, counting observation of the link as just one byte. Require
indistinguishability on agreeing observations; a continuation can be
one of two different legal addresses. The caller may vary it without
changing any input byte. Optimistic rivals can perform arbitrary
computation, predict control perfectly, fuse or reorder calls, and use
both load slots every tick. Keep five ticks from issue through last
load completion. The timing claim assumes there is no additional
architectural channel for inputs or the link. Coalescing into fewer
than one independent invocation per result changes the problem.

Every byte can independently flip validity under substitution of FF.
A conforming return must also distinguish the link. A batch therefore
needs at least Q = sum(16·m + 1) load slots. The target is Q/2 model
ticks plus a bounded drain, including when call lengths vary and the
last tick is half full. A separate bound applies to a lone invocation.

Issue a tile per 512-byte block, alternating phase A and B at each
call boundary. Charge eight ticks per block plus a ninth tick on
the final block of each B call. Use one state per phase to remember
the outstanding core occupations. On the local calendar retire each
instruction 19 ticks after rename. Charge at most 95 live reorder
entries and five retirements per tick. Use one plan for all eligible
contents, with no data inputs to the scheduler.

## UTF-8 forward test

Freeze both entry points before timing the public Rust consumer.
Run one pinned Zen 2 worker. Use the same harness and default x86-64
target for all Rust paths. Include dynamic dispatch, a separate indirect
call per field, result consumption, and all work inside the chosen
caller. Warm the functions outside the counters. Measure user cycles
and instructions without multiplexing, and monotonic wall nanoseconds.
Use 15 shuffled rounds per cell, retain every observation and report
medians. A speed ratio is the median of same-round times of the rival
divided by ours. Prefer wall time for adoption; use cycles for models.

For validation alone include the two assembly entries, the public
boolean, dense and diagnostic wrappers, standard Rust, both simdutf8
interfaces and the simdutf C API. For Protobuf use prost's string
merge (reuse a String) and decode (allocate a String) unchanged except
for the validity check. This caller discards the validation error.
Check the full decoded value or failure, including clearing on failed
merge. Include rotating field lengths and errors near both ends.

Time the automatic entry on aligned hot ASCII (8, 16 and 20 KiB)
against 8m + ½ ticks. For the general entry on the same lengths
and all three valid text classes compare the explicit hot strip
length 80 + 8q. Fit neither to this panel. On forward passes of
128 MiB report both frozen estimates of fresh cycles per line
against the general entry. A pass starts at byte zero and reads the
whole slice; no guarantee that every line is actually cold. For each
comparison score the larger of observed/predicted and its reciprocal.
Test 1.20× per cell without subtracting harness overhead. Keep failed
populations distinct from model proofs and caller performance.

## Distribution and risk

Prefer a pointwise deadline inequality. It persists under every
choice of nonnegative weights. Conversely, if it holds in expectation
for every finite prior, it holds pointwise (concentrate on one case).
Being Pareto-undominated means only that no rival weakly beats every
coordinate and strictly improves some coordinate.

For fresh UTF-8 keep the entire eligibility and correctness contracts.
The time comparison is against the rival's actual bill on the same
batch. Charge every line of a valid call to the rival. Give the rival
every malformed call for free, including its return. Let G and B count
the valid and malformed *input lines*, respectively, across n calls.
The witness gets no oracle telling which are which.

For a serial caller let T be the wall deadline after paying every
startup, stall and drain, and D any rival deadline. For the simultaneous
batch also consider the pipelined policy. In either case, with u = n
for serial and u = 1 for the simultaneous pipeline,

    9 H (T − D) ≤ L (9 B + 200 u)
    H D ≥ L G.

Use signed differences or move negative terms to the other side.
Thus k T ≤ (k+1) D if k (9 B + 200 u) ≤ 9 G. The same statement
applies to weighted sums of deadlines if only the weighted volumes
meet this test. No independence, stationarity, fixed invalid position
or equal length assumption. At 32 KiB mean length and at most 5% of
bytes in rejected calls the comparison factor is at most 1.10.
Outside this region the absolute time bound still applies; a single
early error need not have a small relative slowdown.

For hot calls on the previously defined ASCII domain, distinguish
overlap from a caller that waits for full retirement before the next
invocation. All inputs are ready at tick zero. For the latter caller
the sum of the isolated bounds is (Q + 37 n)/2; compare it even with
the fused rival. In particular Q ≥ 370 n suffices for 1.10×.

## Log ingestion control

Time complete prost decodes of ExportLogsServiceRequest using the
generated OpenTelemetry message types, including allocation and drop,
excluding network, decompression, encoding and consumer work. Only
the internal string validation call differs. Use synthetic packets of
eight records with resource and scope metadata, timestamps, severity,
trace and span IDs, attributes and string bodies. Compare generic x86-64
and znver2 Rust targets on the same host. Verify re-encoding and error
agreement first. Also time body validity in isolation.

The reference mix consists of 100 requests. Give 75, 20, 4 and 1
requests nominal body sizes 96, 384, 4096 and 32768 bytes. Vary the
size within each class. Across records assign 75%, 20% and 5% ASCII,
mixed and dense multibyte bodies. This is a declared workload, not a
population estimate. Separately cross each size with each text class.
Include controls with a bad byte near the start or end of every
body (the request decoder can stop in the first record).

Use 15 shuffled rounds, the same counters as the forward test, and
paired total wall times. A claim over mixtures of measured cells must
use **times**, not a weighted average of speed ratios. Keep both target
builds separate. A faster median on one mix does not imply a Pareto win.

Freeze the short ASCII dispatch separately. Rebuild all three
workers, retaining the original forward test as the scored prediction
panel. Use the dispatch replay as an adoption control, not an
independent timing-model holdout.

## A price certificate for finite mixtures

A row records a cost A, a comparison cost R and two nonnegative
amounts G (credit) and B (exposure). A permitted mixture has total
exposure at most total credit. To certify P·sum(A) ≤ Q·sum(R), give
one nonnegative price z such that on every row

    P·A + z·G ≤ Q·R + z·B.

Multiply by arbitrary nonnegative weights and sum. There is no
requirement to choose the same comparator on every row.

For the short-dispatch adoption panel, use the 40 pure OTLP decode
cells (two builds × four sizes × five text classes). A and R are
medians of the 15 total wall nanosecond readings, with identical
request counts per contender. A is the basic Accelerando caller;
R is the smallest median of stock, simdutf8 basic and simdutf8 compat.
In valid cells set G to the request count, B to zero. In malformed
cells set B to 19 times the count and G to zero. Thus the cap is
5% malformed requests by count. A rational mixture of per-request
costs is expressible by rescaling the row weights by reciprocal
counts and clearing denominators.

Fit this inequality *after* observing the data. It concerns linear
combinations of fixed measured medians, not statistically inferred
performance, medians of ratios or a fresh interleaving of requests.

For the matched control, give stock, basic and compat the same
short-field predicate inside prost: if the length is below 32
bytes and the whole field is ASCII, accept it directly. Leave the
Accelerando paths unchanged. Compare full decodes separately. The
body-only task is unchanged and does not test this substitution.

# Conjunctive service

A sluice has a transit time τ > 0 and a finite list of renewable
reservations (C,D), C,D > 0, D ≤ τ. Acquiring one fresh key starts
all its reservations at the same integer tick s, and delivers at
s+τ. A reservation holds one of C interchangeable lanes on [s,s+D).
No lane sharing during the hold. Different reservations may assign
different lanes to the same key. Equivalently any D consecutive ticks
contain at most C starts. A bandwidth constraint, outstanding-request
capacity and result latency need not be the same resource.

Order requests by nondecreasing release r, breaking ties arbitrarily.
A competitor may serve them in any order. A chain is any word over
the reservations; its width and duration are the sums of C and D.
Include the empty word, of width and duration zero. For all of the first n
requests to complete by deadline d it is necessary and sufficient that

    r[i] + duration + τ ≤ d    whenever i + width < n.

The online scheduler starts request i at the maximum of its release,
the preceding start if any, and start[i−C]+D for every reservation
with C ≤ i. Assign lane i mod C. It needs no horizon. Each bound
consumes the first C positions in a still-busy suffix. A combination
of different holds can therefore be stricter than the maximum of the
bounds from repeating each hold in isolation.

A rate certificate P/Q has P,Q positive, D·Q ≤ P·C for every
reservation, and equality for at least one. The tight reservation
bounds every batch of essential fresh keys. To construct a schedule
one may increase both P and Q by a common factor until P ≥ τ:
a calendar launching at floor((a+i·g)·P/(g·Q)) with integer g > 0
and distinct indices i satisfies every hold. Delivery at launch+P
is then conservative. This use of a virtual pool makes no physical
claim that Q concurrent, identical latency channels exist.

## Matched memory experiment

Challenge the service premise separately from the core proof. For
a candidate sequential cut take τ = 320 user cycles (one ordinary
flushed line less the empty control), 32 reservations held for τ
and one for seven cycles (rounded down from the 20-line slope).
The choice of 32 is an occupancy hypothesis from the chase knee,
not a measured queue size. The implied long-run price is ten cycles
per 64 bytes. Also predict T0 and no-hint validators by transferring
the corresponding lead-24 and one-stream XOR reader medians from
the first panel, separately by page policy. An alternative is to
use the fastest full-line rate in that panel. No rescaling by the
speed of the validator.

Put the proofs' dense entry and the reductions on the same 128 MiB
allocation, then repeat at 96 and 192 MiB. For ablation replace
both T0 instructions with same-length NOPs, or adjust the warm-up,
offset and clamps together to leads 8 and 40. Compare ordinary XOR,
1/4/16 interleaved streams, per-line T0 with lead 24, and bursts
of 1/2/4/8/24 hints for the first lines of the next 4 KiB region.
Check reductions and validators. Run all arms in shuffled order,
15 passes per arm, both page policies, same pinned CPU. Report
cycles and wall time per line. A reader median below 9.5 cycles
per line is a specific red flag for the ten-cycle floor. Test the
1.20× symmetric error target per validator, length and page policy.
Distinguish hints in a trace from actual service on a processor.

## Two-front UTF-8 validator

Use the same boolean function contract for every length. The
accelerando_utf8_dual entry delegates lengths below 32768 to
accelerando_utf8. At larger lengths n, let

    a = floor((n − 3521)/128),   y = n − 3584 − 64a.

Test [0,64) with the initial boundary. At iteration i < a, test
[64+64i,128+64i) and [y+64i,y+64(i+1)), each with its three true
predecessors from the same input. OR the error vectors into a common
accumulator. The intervals cover [0,n−3584); they can overlap by
0 to 127 bytes. Reenter the single-stream loop at offset n−3584.
Apply the end condition only at the true end. Both pointers, the
residual count and the accumulated errors must meet the loop's
existing entry invariant. No intermediate string boundary is assumed.

Before consuming data issue T0 for offsets 64i and y+64i−64,
0 ≤ i ≤ 28. Each iteration looks 28 iterations ahead:
if i+28 < a, hint both corresponding fronts. Otherwise, writing
k = i+28−a, hint offsets n−3584+128k and n−3520+128k. Even the
last two hints address the supplied slice. This gives an explicit
authorization for every line without relying on adjacent-line fetches.

The witness encoder additionally admits 64-bit register subtraction,
logical immediate left and right shifts by 1 through 63, and extended
address registers on T0. Subtraction sets carry on unsigned borrow.
A shift zero-fills and copies the last bit shifted out to carry.
Each sets ZF on a zero result. Charge the new arithmetic like integer
addition under Weir, with both true inputs, result and flags.

## Two-front sweep: cumulative time bounds

The timing domain is an input of q ≥ 512 fresh 64-byte lines,
aligned to 64. Keep the Weir core, including its return, hint,
retirement and rename prices. The two-front entry uses the same
calling convention as the single-front entry. No early exit.
On other inputs only the function contract applies.

Let a = floor((q−56)/2) and z = q−56−a. Give the lines their
acquisition ranks by taking 0 and z−1 first, followed by
1,z,2,z+1,… up to the point at which the first stream reaches
z−1. Skip duplicates and take the rest of the second stream in order.
These ranks permute the input keys; they change neither the bytes
nor the memory dependencies of any load.

Use P/Q cycles per fresh line, P ≥ 8Q, 0 < Q ≤ 40, transit ≤ P.
P/Q must be the price of a tight reservation of the sluice.
Launch rank j at base tick 8+8j; every launch requires a strictly
earlier explicit T0, even at the seam. Assume reliable queueing and
retention to the last demand. Speculation beyond explicit hints is
unnecessary. Begin with the following integer strip:

    interval start     work
    0                  dispatch, setup and 58 initial hints
    24                 tables and first 64 input bytes
    46 + 15i           pair i (0 ≤ i < a)
    60 + 15a           transfer to the shared loop
    61 + 15a + 8i      final 56 single-line turns
    521 + 15a          end condition and return
    538 + 15a          end of strip and retirement

Map every strip tick t < 24 to itself. Otherwise compute
u = t+392+min(floor(max(t−46,0)/15), a−90). Map t to u if u < 8q,
else u+24. This reserves the next prologue without dropping the
current epilogue. Use the reservation machine with lag 416, drain
52 indices and global dilation t ↦ floor(t·P/(8Q)). Share 150
reorder entries and retire at most five per cycle. The release
policy receives the lengths of calls as they arrive, never their
bytes or the length of the queue still to arrive. Rivals get all
keys authorized at release and all computation for free, subject
to the same acquisition rules and first-read replay.

This clock admits a two-price stress test. Permit a rival a
different sluice at a price P′/Q′ ≤ P/Q; it is not subject to the
witness's transit or reach requirements. Compare deadlines after
scaling each by its own rate. Report the rate ratio explicitly;
equality of rates is a separate hypothesis, not a fitted
consequence of a reader measurement.

Write G and B for valid and rejected input volumes in lines. For a
serial schedule charge 52 extra lines per call. For the overlapping
schedule charge 52 once when all releases coincide at zero or 104
once at arbitrary ordered releases. Denote this charge by E. Count
even a rejection at the first byte against the full B. With times
t for the validator and d for a rival:

    d / (P′/Q′) ≥ G
    t / (P/Q) ≤ d / (P′/Q′) + B + E

These inequalities add over nonnegative rational mixtures at fixed
prices. Thus the deadline ratio costs at most the price ratio times
1+(B+E)/G for positive G. Examples for serial calls: at equal prices
mean size ≥73 KiB and ≤5% rejected volume suffice for 1.10; with up
to 5% price disadvantage mean ≥128 KiB and ≤2% rejected volume
suffice. The conditions concern expected volumes and call counts,
not averages of ratios. No restriction on where the errors occur.

## Two-front hardware controls

On the Ryzen 9 3900XT, test the ordinary and huge-page policies
separately. Use the single-front entry and the four-stripe XOR of
all bytes as concurrent controls (same buffer and round, sequential
calls in shuffled order, not parallel threads). The XOR is a reader,
not a validator. Keep both cycles and elapsed time. A machine in a
slow state is still a result.

Offset test: add 0, 512, …, 7680 bytes to 64 MiB. Add 3584 bytes to
128 MiB as the same-page-offset control. Include an experimental
version reserving 7680 rather than 3584 bytes at the end, to shift
the relative page offset by 2048 bytes. Report the paired speed
ratios. Two allocations per policy, 15 rounds each, after an
exploratory sweep of 11 rounds without a bandwidth control.

Service controls: hold explicit lookahead fixed at 28 pairs for
two XOR streams. Compare sequential order with permutations of lines
within a page, of pages within a 2 MiB extent, and of both. Vary
software hints and insert padding that consumes front-end resources.
Use the same permutations in the hints and demands. All these reads
cross the same amount of data. If the price of a line were independent
of order and lead, with the core out of the way, the rates would
agree. No timing or correctness theorem for the controls.

For a separate forward test of the two-front function freeze the
image, code and prediction before measuring. Use per-cell medians of
15 hardware-cycle counts per call. Use paired median wall-time ratios
for comparisons. Include every launch. Treat forecasts of the
validator's cost and hypotheses about a floor on readers as distinct
claims. The mathematical prices remain parameters.

## A service clock without a price input

Let a reference controller use one opportunity per g core ticks
and require delivery by the h-th opportunity after launch. For the
two-front strip g = 8 and h = 40. Keep the controller and its virtual
reservations fixed. Do not give it the physical rate, queue sizes,
latency, future requests or completion times.

The service interface offers opportunities at nonnegative times f(j).
In addition to every physical hold, impose a hold of g ticks on one
lane and transit τ on h lanes. These last two constraints belong to
the witness only. Unused opportunities are lost. A conforming stream
satisfies f(j+C) ≥ f(j)+D for each hold (C,D), including the two
extra holds. At f(j) reserve the opportunity for launch at virtual
tick gj, if any. Its result is available by f(j+h). Use

    Φ(gj+u) = f(j)+u,      0 ≤ u < g.

The core sees a bit at each wall tick indicating whether it is in
the image of Φ. On a set bit advance the reference schedule one
tick. Otherwise issue nothing. Timestamp an arrival by the number of
set bits strictly before it. The complete schedule includes the
stalls, changed release times, true-data readiness, shared resources,
retirement and all physical line launches. The controller starts
empty. For the reference controller, applying this rule to an
identity clock gives the original schedule.

For the eager interface take the earliest stream allowed by the
augmented list of holds, starting at zero. It can be generated
from returns of reservation credits and delivery acknowledgments,
including credits for idle opportunities. It is not a predictor for
the order in which an unmodified CPU serves prefetches. Its price
P/Q is the maximum of the physical prices, g and τ/h. Any price
ratio can be used: it need not admit a representation with P ≥ τ
and Q ≤ h. Compare with the **unaugmented** physical service for the
rival. When a common hold is tight, no sustained gap remains.

For a more general supply, including stalls and bursts, bound both
sides of the service phase:

    f(j) Q ≤ j P + delay,     j P ≤ f(j) Q + advance.

These are analysis hypotheses, not instructions to the controller.
Only the final critical suffix can cost delay + advance extra in
scaled ticks, regardless of the number of releases. At simultaneous
release zero only delay matters. For the eager clock delay = 0 and
a tight hold of C lanes gives advance ≤ (C−1)(P−gQ): every complete
group pays full price, and each residual position costs at least g.

## Hidden faults

The per-execution relaxation may guess the position of a bad byte.
To compare expected times on malformed data, distinguish a causal
acquisition strategy. Fix the layout, service and all public inputs.
An execution records the finite set of distinct acquired keys, the
first launch tick per key, and a deadline. It must pay all holds and
complete all acquisitions by that deadline. Replaying with the same
observed values must give the same answer. If two inputs agree on
all keys delivered in the first execution by tick t, then every first
launch of that execution through t occurs at the same time in the
second. This permits speculation, parallel probes, arbitrary order
and adaptive computation. It rules out free speculative reads, free
cancellation, side information and an offline choice of read order
based on the hidden error. Randomness means a finite distribution of
such correct strategies, drawn independently of the input.

Start from one fixed input. At each of q distinct keys prescribe
any replacement changing the answer and no other observed key.
Order those keys by their first launches on the unchanged input,
breaking ties arbitrarily. On the fault at position j (zero-based)
the strategy must acquire at least j+1 distinct keys and cannot
finish before the j-th eager service launch plus transit. This is a
coupling of different executions, not a fixed-order scan hypothesis.

Under uniform location the expected number of acquired keys is
at least (q+1)/2. The lower bound on expected time averages the q
service deadlines. For a nonuniform prior of total mass M with
each key of mass at most U, charge the first h deadlines at U
each and the next at M−hU whenever h ≤ q and hU ≤ M. The bound is
strongest at h = floor(M/U) for positive U. Compare expectations,
not the average of speed ratios. In UTF-8 the baseline is any valid
slice of whole lines and the fault can be any malformed replacement
within the chosen line.

For an isolated q-line slice take probability at most 1/10 on
rejection, uniform among the q designated replacements conditional
on rejection. At q ≥ 1168 (73 KiB) and a physical reservation tight
for the witness as well, the same full-validation deadline is at
most 1.10 times any causal rival's expected deadline. This statement
survives mixtures of trials (the valid input, size, placement,
fault values and strategy may all vary), provided each conditional
experiment satisfies the hypotheses. A strategy may know the prior,
not the hidden position. Rare but predictably early errors are a
different prior; the original zero-credit comparison still applies.

## Matched acquisition prices

For each page policy measure single-front and two-front XOR
reductions with the validators' addressing code. Retain the sequence
of input operands, hint addresses, setup and control. Accumulate
the aligned windows, including any overlap, in place of the UTF-8
classification. Preserve the other memory operands. Remove vector
arithmetic not touching memory, or substitute one NOP or one zero
idiom per such instruction. The final reduction differs. Include
plain XOR with 1, 2, 4, 8 and 16 strips. Check every answer.

Measure 15 shuffled rounds, two launches. Use 256 KiB as a cache
control. The streaming settings are 80 MiB + 7168 bytes, 96 MiB and
96 MiB + 3584 bytes. Quote the median cycles per line for each
launch, page policy, length and arm. Pool the streaming cell medians
by their median per arm and page policy. For each validator forecast
its price using its own NOP-padded reduction, and also report the
other reductions as ablations. Estimate the rival price by the best
pooled full-input plain XOR, including the staggered strip sizes in
the panel. Both are forecasts; no measurement certifies a constraint.
An unequal-price sensitivity analysis can assign the witness the
service of its order and the rival the best service it might attain
on the same processor. A scanner faster than all readers contradicts
their proposed use as a floor, not its functional certificate.

## Arrow span experiment

The dense basic borrow has the same result contract as the basic
borrow. It consumes the dense validity decision without a second
pass. In arrow-data 60.2.0 replace only the whole-span validator in
utf8_span. This call immediately discards the error. On success it
requires a borrow of the very same bytes. Leave the checked slicing,
per-offset character-boundary tests, and the slow diagnostic scan via
std::str::from_utf8 intact. Require equality of acceptance, retained
buffers and rejection messages, including invalid offsets, split
characters and bytes outside the addressed span.

Time ArrayData::try_new on existing offset and value buffers.
Include buffer reference counts, array construction, checking and
drop. Exclude data generation, page allocation and loading from
storage. Use contiguous synthetic UTF-8 columns of variable-length
fields. Compare stock, simdutf8 basic and compat, C++ simdutf,
the automatic and dense Rust borrows, and the original single-front
function. Time the UTF-8 operation separately. The cost certificates
end at the assembly returns; the caller comparison is empirical.

Use arrow-data 60.2.0's Utf8 arrays with i32 offsets. The trial
spans contain ASCII, mixed (mostly ASCII with accents or multibyte
records), or dense multilingual text. Vary individual record sizes
around the target width. Add corruptions near the first and last
byte. Benchmark 32 KiB through 16 MiB on reuse, with alignment and
offset controls, and 48, 112 and 152 MiB plus fixed residuals for
streaming. Do not infer residency from size alone. Use a 2 MiB
aligned allocation and record the actual huge page backing.

Before scoring, bind the full case matrix and sources in
column.json. First, transfer the
two acquisition prices from the matched panel to the streaming
validator calls. For the single front
also compare the empirical price directly (its v1 service envelope
need not include that price). Second, price each two-front call
using a contemporaneous matched NOP reader on the same allocation
to condition on the memory state. This second comparison is a
paired control, not an advance prediction. Neither clock prices the
whole Arrow caller. Retain both launches. Report 1.20× symmetric
misses on all streaming, aligned, integral-line, valid cases and
separately compare with four-stripe XOR. The two-front advance
forecast is (q+52) times its matched price. For the paired control
use (q+52) times the median of that cell's NOP-padded two-front
cycles/line. The original entry's empirical forecast is q times
its matched price. Do not use any of the column results to fit
the predictions. For Arrow, report paired
wall ratios by content, size and offset. No winner is presumed.

## Checkpointed two-front validation

The brake entry has the same all-length function contract, with the
same split and tail as the two-front entry. Before pair i test the
accumulator for zero. On failure return false via VZEROUPPER and RET.
Otherwise start a fresh accumulator with the first quarter's signal.
The last pair flows into the ordinary tail. Thus k completed pairs
means the checkpoint before k failed or k = a. On either path every
checkpoint before k passed. The three preceding bytes of each lane
come from the actual input even when the lane is first in a pair.

On the two-front timing domain charge all unique explicitly hinted
lines, even the ones never demanded, and drain their reservations.
The timed witness starts with the same prologue, marks each pair's
checkpoint as part of its 15-tick tile and, if k < a, replaces the
transfer and tail by the failed checkpoint and return after draining
the last completed tile. The accepted case keeps the existing strip
bound. For z = q−56−a charge the prefix of ranks of length

    h = 58 + 2k − min(58 + 2a − q, max(0, k+30−z)).

Duplicate hints explain the subtraction. This gives h = q at k = a.
Use h in place of q for the reserved service interval and for the
epilogue gap in the time deformation. Keep the original physical
permutation (computed from q, never h). The effective length is an
accounting quantity: input-dependent placement is permitted in the
offline clock. Do not infer an online core dispatcher from this rule.

Separate authorization and consumption. A ranked reservation of
width h still needs a prior request for every rank below h and a
delivery before every use. The number of ranks required to have
a demand can be smaller than h. A full scan retains the coverage
obligation on every rank. Restrict physical reservations to the
preimage of the active prefix under an in-range bijection. No
address outside the input can authorize an active rank.

Compare fault cost to the same hidden-location game. Charge the
solver-independent service clock for *all* active ranks, including
the lookahead on an early exit. Use the first checkpoint whose
survey contains a failing lane, not the first differently valued
byte: a change can first fail in the next line or at end of input.
An average over corrupted lines requires a uniform hidden location;
the opposing strategy can still choose its own acquisition order.

### Causal truncation

A strategy can commit to a fixed order of keys yet stop at a
data-dependent prefix. For a reach of H ranks require that a
shorter bill can be distinguished from a longer one on the keys
at least H ranks before the first omitted launch. Check this in
both directions for every pair of inputs. Combined with the
service guarantee that rank j returns by the opportunity at j+H,
the active set of launches up to any time is determined by the
information then available. Also require the answer to be
determined by the acquired keys. This is a single-call property of
acquisitions, separate from causal selection of core jobs.

### Hidden-location price guarantee

Take any valid base and for each line choose any mutation confined
to that line which changes the answer. Give each of these q trials
equal mass. Against any causal acquisition competitor on the same
sluice, compare the *entire* cost distributions. Use a common price
P/Q in the saturation region. For every nondecreasing loss L:

    sum over faults L(Q × checkpointed deadline)
       ≤ sum over faults L(Q × rival deadline + 112P).

This includes threshold exceedance counts. It compares distributions,
not runs paired by physical line. It holds for a fresh independent
random choice of competitor too, by averaging. A model deadline
charges outstanding hints through delivery, not just the time at
which the answer can first be known.

Use exposure ranks 2j for j < z, 2(j−z)+1 for z ≤ j < 2z and j
thereafter. These are distinct ranks below q. They track when a
line's possible errors are exhausted, not when the line first
arrives. A mutation can affect only tests at that line, the next
three bytes and possibly the end condition. At exposure rank i the
bill is at most i+61, plus 52 ranks of drain. The rival incurs at
least i+1 acquisitions on the trial of rank i in its own order.
In particular the mean-time factor is at most 1+224/(q+1).
For q ≥ 2240 (140 KiB) even an arbitrary mixture of the valid base
and its uniform-location failures admits the 1.10× comparison.

For a nonuniform line prior with integer masses m_j, let H be
the sum of the masses plus min(m_j,m_k) once per unordered pair.
This charges the cheaper of two faults for the later observation.
H is invariant under permutation and attained in the rank relaxation
by probing in descending mass order. Equivalently, after sorting
the masses, H is their dot product with 1,2,…,q. If n is the
valid mass, the rival's cost in line units is at least nq+H.
The corresponding upper budget is n(q+52) plus the weighted sum
of min(q+52, exposure(j)+113). Compare the two sums without
normalizing the masses. The two unit prices can differ. Sorting by
mass gives a relaxation, not necessarily an implementable program.

## Linked UTF-8 dispatch

In the checkpointed image the large ASCII loop transfers the first
non-ASCII block and everything after it to the brake entry. Only
the destination of the six-byte escape branch changes. The taken
edge carries the remaining slice and the original caller's return
address. The callee accepts any length, drops any prefix already
certified ASCII, and never reads outside that slice. A hot ASCII
trace is unchanged except for the untaken branch displacement.
Verify the emitted instructions against the linked image, the
unaffected control-flow regions against the previous contracts, and
the charged jobs after retargeting.

The Rust dispatch uses the checkpointed image on supported hosts.
The dense path calls the brake entry at 32768 bytes and the
single-front entry from 128 to 32767. The automatic path skips
the ASCII search at 32 MiB and above to favor streaming columns.
Otherwise use the ASCII entry for non-dense inputs and for dense
inputs below 128 bytes. Retain the short Rust guard below 32.
These sizes are policy choices. The timing certificates concern
the selected entry, not runtime feature discovery or a diagnostic
second pass.

### Checkpointed Arrow transfer

Repeat the fixed Arrow panel twice with the checkpointed image,
reporting whole-constructor ratios against the automatic entry.
Freeze the new sources and entry sites before either launch. The
prediction trial transfers the same two prices from the old escort
panel without fitting. Predict the valid two-front span costs at
(q+52) times the two-front price; use the automatic path at every
streaming size. Retain the old single-front forecast and the 1.20×
criterion. For the paired control use a reduction of the new image:
keep both memory streams and all branches, make the checkpoint test
a known zero and replace classification with XOR and padding. Audit
both read sequences. This price is contemporaneous. Also report the
two failure positions separately; neither pays for an idealized
immediate stop. Count all valid streaming losses, compare whole-call
and span time, and keep the distinction between SIMD validation and
the caller's slow diagnostic scan.

### Failure position and executed length

For a large whole-line call let q be the line count,
a = ⌊(q−56)/2⌋ and z = q−56−a. If every bad stencil lies
in line j, with at least one bad stencil there, the number of
completed pairs is exactly

    k = min(a, j if j < z else j−z+1).

A zero-filled input with FF at the start of line j satisfies
this hypothesis (the failing successor check is inside the line).
The dynamic instruction counts from entry through RET are

    113 + 73k + (4 if k < a else 2139).

The control on valid data uses k = a. This is a trace count,
not the number of rename groups, micro-ops or cycles. Count both
sides of the split: line z−1 arrives early as a halo, but its
first byte is not validated until late.

For the fault experiment call the linked checkpointed function
directly. Compare the median retired-instruction differences from
the line-zero failure on identical lengths with the predicted
differences. Allow 0.01% of that difference or 8 instructions,
whichever is larger, for sampling noise. Measure cycles and wall
time too; do not require that time be proportional to instructions.
Use all-zero, line zero, line one, first quarter, both sides of the
split, third quarter, first tail and last line. Use 256 KiB, 256 KiB
plus 64, 80 MiB and 80 MiB plus 64, ordinary pages, 21 shuffled
rounds. Report the full path fraction reached by each exit; physical
cache state after early exits is not assumed fresh.

## Service identification experiment

Distinguish a moving memory price from a fixed core bottleneck on
one Zen 2 machine. These are falsifiable hardware forecasts. They
are not hypotheses of the schedule proofs. Use cycles per 64-byte
line and symmetric multiplicative errors on cell medians. Keep
one 256 KiB resident control and two displacements (64 MiB and
64 MiB + 3584 bytes) under ordinary and requested huge pages.
Observe backing; use the request, not the outcome, as the label.

With H pairs of explicit lead, consider the empirical family

    T = max(p, g, τ/(2H)).

The experiment counts nominal hint distance, not the formal 40
launches of safe lookahead. τ is an effective fitted parameter,
not an identified memory latency. A price for one access pattern
is never inferred to be a physical floor on all rivals.

Vary g on the XOR reduction of the two-front checkpointed image.
At H = 28 insert 0, 20, 48, 80, 128 or 176 one-byte NOPs per pair;
alternatively add 6, 8, 11 or 14 serial three-cycle nominal integer
multiplies in an independent loop-carried chain. Measure g directly
on the warm control (16 calls per reading); do not infer it from
the counts. At lowest g vary H to 12, 16, 20 and 24 by moving both
hint addresses and adjusting the prologue and hint handoff. Also
measure H = 12 with 128 NOPs and with 11 multiplies. Keep load
offsets and coverage; verify the returned checksums including the
doubled seam. Use fresh physical space for a short 8 MiB (+ the
same displacement residual) NOP probe before the timed call, and
another after. Preserve the split modulo 2 MiB. Include a separate
four-stripe probe of the same length. Rotate among disjoint regions,
shuffle the long arms, and place a real validity call between its
two probes in validation. Time two independent truth controls,
the checkpointed and single-front validators, on identical data.
The single-front uses its own NOP reduction.

Run one foreground rank. Vary memory demand with zero, one or two
other ranks each reading a private 96 MiB arena at a specified
target duty. Record delivered reader bandwidth and placement.
Group training by (peers, target active percent): (0,0), (1,60),
(2,90). Do not time either validator on the large arrays here.
Use 11 independently shuffled rounds in every cell. Freeze the
parameters before running (1,15), (1,100), (2,65), (2,100).
Test the following rule on the latter states without refitting:

* For each page policy and displacement, learn the median ratio
  of long control (zero extra NOPs, H = 28) to
  leading matched probe, over training-state medians. Do this
  for each front pattern and also with the four-stripe probe.
  Use this scalar times the leading probe as p. Use training
  medians of cached costs for g on the sweep and model floors
  8 (paired), 9 (single) on validators. Select integer τ in
  0…600 minimizing summed absolute log error on the training
  lead sweep including H = 28, smaller wins ties. Use the same τ
  for the two-front validator; single-front uses max(p,9).
* Report all holdout medians, including both delay mechanisms
  and the lead variants. Also score fixed τ = 320 and zero.
  For validators compare the primary rule with a four-stripe
  substitution, the hindsight minimax constant per validator and
  the previous call (rounds after the first, within the same cell).
  Report geometric mean symmetric error as well as the maximum.
  Compare previous-call and leading-probe round errors on identical
  rounds. Use the trailing probe for drift only.
* Require at least a 1.5× range over load states at fixed geometry,
  maximum error ≤ 1.10× on validator cell medians and lower mean
  log error than each null at its corresponding resolution to
  call the transfer successful. Insufficient range is inconclusive.
  Separately score the sweep at 1.10×. Preserve all failures.

### Hint-lead challenge

Do not infer the winner of a validator contest from the reduction
sweep. Test the checkpointed validity function itself. Change only
the two initial hint addresses, their prologue count and the handoff
comparison to realize leads of 8, 12, 16 and 20 pairs. Retain two
linked copies of the original 28-pair lead and the exact single
front. Include a 48-NOP intervention on the 28-pair validator as
a separate timing control. The short pilot on each side of a paired
call always has 28 pairs of lead. Reuse the gear protocol with all
seven loads and repeat in reverse order. Also include 4 and 24 in
the four held-out load states. All lead and padding interventions
are experimental challengers, not yet certificates.

The primary proposed break is H = 12 against H = 28. Compare
median same-round wall ratios on identical valid 64 MiB columns,
including the +3584 displacement. Count a replicated 10% break
only if a contender beats **both** original copies by more than
1.10× in **both** launches of the same cell. Report the worst
slowdown too. Do not pool a deliberately contended machine with
an otherwise idle one for a speed or economic claim. Freeze all
inputs before measuring. Run malformed-seam controls separately
from timings.

## Parameterized hint distance

For the checkpointed image certify H = 12, 16 and 28 pairs.
The split z, the checked pair count a and every test and data
address are independent of H. Shift branch destinations by the
number of removed prologue instructions. Seed the two hint pointers
at (H+1) lines after the start and H lines after the split; for
i = 0…H issue the hints for lines i and z+i−1. Before each pair
with i+H < a request lines i+H+1 and z+i+H; otherwise request
q−56 + 2(i+H−a) and its successor. For arbitrary byte lengths
interpret the latter offsets relative to the start of the last
3584 bytes. All hints, including unused ones, must remain inside
the input. Use identical all-length validity and safety contracts.

For q integral lines the distinct launch count before the common
tail, with k pairs executed, is

    2H + 2 + 2k − min(58 + 2a − q, max(0,k+H+2−z)).

On full completion charge q instead. The shared tail prefetch
at distance 24 must witness every additional launch. Do not import
the 28-pair transit guarantee for an entry with shorter reach.

For the 15-tick pair calendar let R = min(40,2H−13) and
D = R+12. Choose the gap g = 8 and the safe reach h = R.
With B active launches the per-call drain is at most D line
prices. Use ticks t < 24 unchanged. For t ≥ 24, set

    s(t) = t + 8(R+9) + min(⌊(t−46)/15⌋, a−90).
    wall(t) = s(t) + (24 if s(t) ≥ 8B else 0).

All natural subtractions saturate at zero. The taper depends on
the original input length, not the stopping index. Only the gap
between calls uses B. The last 90 pair periods have no added tick:
90 is the excess 538−8×56 of the final drain over the tail's
line budget. Check every probe against the physical ranks. In
particular, a hint at offset 2 in a tail row may request rank
j+24. It must precede that launch, not just its use. The hardware
fit of a transit parameter is not used in this construction.

| H | R | D | front through first checkpoint (exclusive) |
|---:|---:|---:|---:|
| 12 | 11 | 23 | 81 instructions |
| 16 | 19 | 31 | 89 instructions |
| 28 | 40 | 52 | 113 instructions |

The saturation envelope is a common tight rate for the original
and guarded machines. At line price P/Q this requires P ≥ 8Q
and transit ≤ RP/Q. A shorter hint lead reserves fewer early
launches but supports less transit latency. The stopped-path
dynamic length changes by 2(H−28) instructions. The shift for
uniform single-line mutations is D+60 line prices. The 1.10 mean
ratio holds at q ≥ 20(D+60): 1,660, 1,820 or 2,240 lines respectively,
for any fraction of such calls and a clean base otherwise.

### Selecting a hint lead in Arrow

Compare the automatic adapter at H ∈ {12, 16, 28}. Hold the two
size thresholds fixed. Keep the Arrow controls, boundary checks and
15 permuted rounds from the checkpointed transfer. Rank by wall time of
`ArrayData::try_new`, including all work outside the span check.
The isolated checks and matched readers are diagnostics.

Use 72 MiB and 72 MiB + 3,584 bytes with 96-byte nominal rows,
all three text families and both page requests. Score all twelve
aligned streaming cells equally within each launch. Include
reused 256 KiB and 4 MiB columns, an offset mixed span and early and
late errors as controls outside the score. Run with zero, one and
two continuous readers on distinct last-level caches, then in reverse.
Each reads its own 96 MiB buffer as in the service experiment.

Take the median paired time ratio to H = 28 per cell. For each
sweep take a geometric mean with half the weight on the idle launch
and a quarter on each loaded launch. A replacement must improve both
sweeps and cost at most 1.10× either other lead on every streaming
cell in both sweeps. Among qualifying replacements take the smallest
worse-sweep score. Otherwise retain H = 28. Report the controls
separately. The weights price a deployment choice; they are not a
claim about workload prevalence.

### Common-service obstruction

Fix any sluice, even outside saturation. A machine with no larger
gap and no shorter reach accepts the other machine's opportunity
stream. Its earliest j-th opportunity can only advance. In a guard
of reach R, a tight rule has at most R channels: a hold is at most
the guarded transit, which costs at most R line prices. Hence
phase advance costs at most R−1 line prices, including bursty supply.

On a valid call of q lines, all three leads pay for q launches.
Their budgets drain R+12 opportunities. If the short machine has
deadline S and the longer machine uses its earliest calendar with
deadline L, then

    (q+13)L ≤ (q+R_long+12)S.

This compares the actual model deadlines, not just two upper
bounds. The clock may depend on the workload and co-readers, but
not on which lead is chosen. A reproducible larger inversion on
silicon cannot be fitted exactly by changing that common clock.
This test does not exclude a model with bounded prediction error.

## Checkpoints with paid speculation

Use the same service and Weir resources. All invocations are
independent, released at zero; lengths, layouts and loop counts
are public. A context exposes only the live bit of the service
clock and the index of a failed checkpoint at its resolution.
The controller may retain past signals. A policy must issue the
same commands on equal histories, even on the failing input up
to (but not including) the first observable divergence.

Predict that each checkpoint continues. In the local, unstretched
calendar, checkpoint i's turn starts at 46+15i. Rename its vector
test and branch at offset zero; issue them at offsets 11 and 14.
The branch completes at offset 15. Consume the outcome on that
edge, before issuing another turn. Use the stretched date of the
edge, further delayed by the live service clock. No checkpoint
guards the final tail. Branches on public lengths and loop counts
need no verdict input.

If checkpoint k fails, pay the prefix through turn k inclusive:
u = k+1 complete turns. Keep the wrong-path operations after the
branch in the paid schedule and erase them from architectural
execution. Their addresses follow the same fixed continuation as
on success. They cannot commit, and they release reorder entries
on the same schedule as live operations. Do not cancel their
requests. Pay B = hinted(q,u) launches, even if u is the final
turn. In particular, do not issue or charge the tail on failure
of the final checkpoint. Resume at the two-instruction rejection
exit 14 local ticks after resolution, once even the speculative
core work has drained. This allows immediate kill and delayed
redirection. A successful run still pays for all q lines and the
entire ordinary tail, whether its final answer is yes or no.

Use the same stretch and 24-tick hole as before with the paid B.
The next context can start at 8B. The failed branch must have
resolved by then and by the first change to the local clock.
Charge the core on the complete physical transcript. Require its
projection onto surviving instructions to be the architectural
trace. In particular restart after a squash with the committed
register versions. Use the same answer replay and indistinguishable
input requirements and the same rival relaxation.

A command history up through an opening records the local clock
progress, renamed instructions with their local issue schedule
and I/O labels, launch prefix and handoff. Release follows rename
by 15 local ticks. None of the recorded instructions may issue
before rename. Knowing progress identifies which local issues
and releases are due; knowing input layout and rank identifies
each launch address. No future wall timestamp is an output.
Between openings stall. Check the history for the entire batch,
not only in isolation. A schedule computed with the stopping
position as an argument is a certificate only if it equals this
causal execution, including start times of all later contexts.

The reception of one bit or index per event, dispatch of a static
calendar, branch prediction and checkpoint discard are model
rules. They do not describe an inferred silicon scheduling policy.

The nominal clock which drops uncommitted work is retained as
Brake.Offline. On every valid input its cost agrees with the paid
policy. Use the latter for fault prices. Neither models overlapping
contexts as a serial caller waiting at each return.

### Generating the branch signal

At tick t take the most recent verdict for each context strictly
before t, defaulting to ordinary completion. Compute tentative
start times from those choices. For each context which has not yet
failed, poll only on a service opening and only at the checkpoint
whose resolution edge plus tentative start equals the count of
earlier openings. Emit its index exactly if the test fails.
Checkpoints have positive, strictly increasing resolution edges.
Require the generated signal to be unique. Neither a later test
nor the current signal may affect the decision to poll. The current
signal may affect issue on this opening. In model time a failure
is consumed with zero additional delay; delayed kill would require
a different wrong-path charge.

### The price outside saturation

At physical price P/Q the guarded controller's sustained offer
price is exactly max(P/Q, 8, τ/R). This formula includes the
guard's pacing cost; it is not a lower bound on other controllers.
On the candidate sequential cut (32 lanes held 320 ticks, one held
seven, transit 320), the physical price is 10 and the three guarded
prices are 320/11, 320/19 and 10 respectively. Only H = 28 saturates
there. No measured winner is thereby entitled to the same theorem
on the same cut.

## Price of ignorance about error locations

On N distinct keys give key i a nonnegative integer weight mᵢ.
Let M be the sum. Use unnormalized masses; every rational prior
has this form. Let G be the sum of |mᵢ−mⱼ| over unordered pairs.
When NM > 0, G/(NM) is the Gini coefficient of the key weights.

Counting observations starting at one, the cheapest order pays
T = M + ∑ᵢ<ⱼ min(mᵢ,mⱼ). Then

    2T + G = (N+1)M.

Any order costs at most T+G. This is sharp: reversing a cheapest
order changes each position r into N+1−r. The difference between
the best and worst orders is exactly G. A key's position in the
witness need not be its address or the rank of its first request.
Any injective tag from 0 through N−1 that majorizes its cost will do.

Suppose the witness pays at most N+D line prices on any input and
at most tag(i)+1+E when a fault at i changes the answer on a valid
base. Give the base weight V. Charge every causal competitor for
the distinct observations it needs to distinguish these trials.
For each such strategy the rival floor is VN+T, and the witness
budget is at most VN+T+VD+ME+G. Use the respective line prices of
the two machines. With equal prices a sufficient condition for
at most 1.10× mean time, independent of the arrangement, is

    20(VD + ME) + 21G ≤ 2VN + (N+1)M.

No independence between fault weights, base content and the
witness order is required. Conditional guarantees can be summed
with nonnegative weights. Do not apply the single-key floor to a
malformed input outside the specified fault family.

On the checkpointed UTF-8 path N = q. If the first failed check
is k (or k is the number of pairs on completion), 2k is at most
the exposure tag plus 3. Ordinary launch count is at most 2k+58.
With speculation it is at most 2k+max(58,2H+4), including a
possible overlap at the split. Thus E = D+2+max(58,2H+4). For the
12- and 16-pair calendars this is the original allowance; the
28-pair calendar pays two more line prices. A sufficient
length for a uniform fault location and any mixture with its
valid base is q+1 ≥ 20E. These are single-call bounds in the
saturation envelope, not measured time predictions.

### No fault-location model

For arbitrary rejected inputs give the competitor a rejection for
free. Take a finite rational mixture of ready batches, including
singletons. In each batch let W and V be total and valid input
volume in lines. Let P/Q be the price of the guarded witness
machine and R/Q the price of the rival's service. They can vary
with the batch; normalize the rational quotations to any common
denominator. A witness invoice is at most (W+D)P, while the rival
owes at least VR. Add these bounds with the mixture weights.
They include one drain per batch, even on failure.

For H = 12 this gives a 1.10 ratio if at most 5% of the priced
volume is rejected and the witness price is no higher. With
P ≤ 1.05R, it suffices that at most 2% of the priced volume is
rejected and mean total volume per drain is at least 1,024 lines.
Weight volumes and the count of drains by R as well as probability.
With constant rival price these reduce to byte share and 64 KiB.
There is no condition on the arrangement or number of corrupt
bytes in a rejected input. Require nonempty batches for both
statements. These price envelopes are hypotheses, not fits.

## A retirement bound on explicit requests

For one full invocation under Weir with finite reorder storage,
consider all schedules of its instruction trace. Do not assume
the witness's calendars, order of launches, spacing, two streams,
pacing, or policy. For a lower bound keep just:

* Nondecreasing rename and retirement times by instruction index.
  At any tick at most E instructions have renamed but not retired.
  A split instruction occupies one entry.
* Each required line launches after the rename tick of some
  explicit request for that line and arrives τ ticks later, by
  the deadline. No inferred hardware requests or initial fills.
* For selected reads using a line, retirement waits at least δ
  ticks after its arrival. Other instructions may be free.

Here E and τ are parameters. For any instruction i preceding
request h with i+E ≤ h, i retires no later than h renames.
Consequently, if a read of key x precedes every possible request
for y by at least E instructions, launch(y) ≥ launch(x)+τ+δ+1.
Apply the rule transitively. Independent calls could hide this
latency; the bound is on the duration of a single call.

For checkpointed UTF-8, number the turns from 0 and the instructions
within a turn from 0. Each turn has 73 instructions. At index 3
a split read straddles the address immediately before the first
front's current line. It needs both lines; take δ = 7. In turn i
the first hint is at index 25. Until the overlap at the midpoint,
no earlier instruction can authorize first-front line i+H+1.
Thus if E ≤ 73d+22, follow the chain of lines

    1, 1+(H+d), 1+2(H+d), … < z−1

where z is the split in lines. For q ≥ 512, each link costs at
least τ+8. This test uses the entire ordinary trace, not a
prefix assumed to repeat indefinitely. Applies to any valid
input in the streaming timing domain. Compare against the actual
attainable calendar of another image on the same model.

On the candidate sequential cut the H = 28 one-call calendar
finishes by 10(q+52). For valid q ≥ 4096 the bound forces
every explicit H = 12 schedule above 1.10 times that number at
E = 150, and above 1.05 times at E = 224. The latter is a window
sensitivity check, not a claim about Zen 2's scheduler.

Retrospectively test this obstruction on the archived lead sweeps.
Each streaming arm reads valid ASCII and contributes one call per
reading. For both reorder budgets report how many H = 12 cell
medians (user cycles) fall below the finite floor, separating
idle from competing readers. With m links the greatest integral
transit compatible with a median C is at most ⌊(C−8m)/(m+1)⌋.
Do not infer latency from this test: any premise, including
freshness, authorization and correspondence of cycles to ticks,
can be responsible for a breach.

## Hot UTF-8 with non-ASCII islands

Preserve the three checkpoint images. In a fourth image take
H = 12 and redirect only the large ASCII escape to a new entry
at the end of the image. Test the two dispatchers separately.
The new entry, Mosaic, has the same all-length UTF-8 ABI, no
padding and no trusted state from the caller. Below 704 bytes
use the single-front entry. Otherwise:

1. Validate the first 64 bytes with the existing two windows.
   Validate 256 more bytes in eight windows with true predecessors.
   After every such 256-byte pass, reject any accumulated error.
   The high nibbles of the last 32 bytes seed the next probe.
2. At the start of a probe at least 448 bytes remain. Test the
   sign bits of the next 128 bytes together with the seed. If
   any are set, validate 256 bytes starting here. Otherwise skip
   128 and test the next 128. If these contain a high byte,
   validate 256 starting at the second group. If both probes
   pass, skip both and carry the reduced second group as seed.
   Its high bits are clear. On every skip, the preceding three
   bytes as well as the skipped bytes must be ASCII.
3. When fewer than 448 bytes remain, return to the original
   single-front loop with at least 64 bytes remaining. Preserve
   the accumulator, end pointer and tables. Test for an incomplete
   final scalar only at the actual end.

For a long entry the checked frontier lies 256 bytes past RDI at
each choice between probing and finishing. RSI holds end−704 and
R8 holds end−64. The probe advances RDI before reading and a
second-group hit advances it another 128. All reads, including
those on rejected inputs, remain within the slice.

### Buffered service

A timing instance between the L1 and explicit-request experiments.
Use one System V call to the adaptive entry with arbitrary initial
alignment and length ≥512. Count setup, all dynamically reached work
and return. Use the same weir-v1 jobs and ports, ideal control prediction,
and retire in order on a straight clock 19 ticks after rename, up to
five instructions per tick. The input alone starts outside the core.
Constants, stack and return link are hot.

Number the physical 64-byte input lines from zero, starting with the
line containing the first byte. A supply calendar A gives deadlines in
ticks for successive lines. A(0) includes initial transit. By t at
most i distinct lines may be observed if t < A(i+1). A sequential
reader may take line i into a W-line circular buffer at A(i+1). It can
issue any demand hitting that line from then until just before
A(i+1+W), with no extra service for a repeat. The window is on the
issue of the load; subsequent execution uses its captured bytes. After
the last line, extend the calendar for eviction accounting. Hints do
not confer additional bandwidth. Mark every charged line on a split
load. This is a continuously supplied stream with a finite lookahead;
it assumes a separate engine can keep up, not that a particular CPU
prefetcher will do so. W limits residence, not total input length.

Grant the rival arbitrary access order, permanent retention and free
computation, including prediction of control but not of unobserved
data. On a valid input it must distinguish changing any single byte to
FF with the rest of the caller fixed, hence pay through the last line.
Compare the same calendar, initial state and input. A proved upper
bound requires an attainable core schedule with demand times extracted
from the same jobs as the executed machine trace. The scheduler may
know the path; this experiment targets offline schedules.

A sufficient certificate can overreserve execution resources and
latency without changing rename groups or producers. The actual plan
must still pay the exact jobs. Concatenate intervals at drained
boundaries. Registers retain their values, but no readiness or port
obligation survives the boundary. Retirement can overlap it.

Use two alignment profiles. Narrow requires a 32-byte aligned base.
Wide allows any base. In either profile the clamped last guard, dense
validation and tail may charge every data load as split. A generator
can propose arbitrary calendars; the kernel checks rename order, all
start and duration constraints, the resource invoice including overlaps,
register readiness and the exact job count.

Write x for the byte position relative to the slice, r(x) for its line
rank, and let F(x) ≥ A(r(x)+32) be any nondecreasing timestamp. A potential u(x) ≥ 0 is only needed at
x = 64 mod 128, with x ≥ 320. Use zero elsewhere. The following are
sufficient for a deadline D including retirement:

* F(x)+226+u(x) ≤ D−19 and ≤ A(r(x)+W−1) through the slice.
* Advancing F by 512 bytes supplies at least 2c+5 ticks, where c is
  4 in narrow and 8 in wide.
* For every eligible probe (the above grid with x+448 ≤ length),
  F+u must increase by at least c+2 to x+256. If any sign bit is
  set in [x−32,x+128), require at least 80 instead. If one is
  set in [x+96,x+256), require at least 80 to x+384 as well.

Only constraints at possible boundaries matter. Ignoring a possible
branch outcome needs proof; requiring every outcome is safe. A run
of seven clean tiles retires its shared timing overhead out of the
two extra ticks per tile. For shorter runs a single tail allowance
of 14 ticks suffices. A dirty tile costs at most 64 plus two for the
next branch. The potential can rise when validation falls behind and
fall again as clear spans recover. Its peak controls the buffer needed,
not its integral or the cumulative number of non-ASCII bytes.

For a batch, lines are distinct (call, line) pairs, even if two
buffers would have the same numerical address. Make independent
inputs available from tick zero. Supply the slices in call order,
with the next slice taking over the unused slots of the same circular
buffer; extend each local clock through overwrites by later slices.
The aspirant must pay for the whole service prefix. Rivals may
reorder, speculate, retain and fuse without restriction subject to
the same information and supply limits.

With fixed spacing s and N input lines, exact sustained price sN
requires a core interval of only sN ticks including setup and the
terminal path. Retirement can cross the boundary. Use the initial
slack F(0) as a common startup cost and require the core deadline to
be F(0)+sN. A decreasing delay of F relative to the service clock can
absorb the constant end allowance without a per-call tax. In a finite
serial test keep the startup and the last retirement. The argument
does not identify fixed service spacing with measured clock cycles.

A constant-price instance takes s ≥ 2 (wide: ≥ 3), a peak B and
M = B+226. Use at least 4M input lines and (W−33)s ≥ 2M with
W ≥ 33. Set F(x) = A(r(x)+32) + max(0,M−⌊r(x)/4⌋). Allow one
potential value per 128-byte cell through the active grid; lower
bounds on the rise of F over 256 and 384 bytes are 4s−1 and 6s−2.
Consequently the relative budget check is independent of absolute
placement, except for the alignment profile. The exact sustained
charge is s per input line, the once-per-batch allowance is the
initial transit plus 32s+M+19 ticks.

View the budget as a graph of cell indices. From each eligible i,
always include i→i+2 with work c+3 and funding 4s. A high byte in
the first probe with carry adds an edge i→i+2 with work 81 and
funding 4s. A high byte in the second probe with its preceding
32 bytes adds i→i+3 with work 82 and funding 6s. No path in this
graph may spend more than its funding plus B. This is equivalent to
existence of a potential with peak B. The graph admits extra paths;
the equivalence concerns the budget test, not machine optimality.

For example, allow any cluster of high bytes with at most 96
bytes of separation from first to last, with a distance of at
least 4000 between different clusters. This suffices at s=3,
B=69 for 32-byte aligned slices and at s=4, B=65 regardless of
alignment. A checked instance has 48 copies of U+00E9 followed
by 4000 spaces every 4 KiB, starting 13 bytes into a line.
At 128 KiB, s=4, W=179, initial transit 12, pay 8196 ticks per
ready invocation plus 450 once. For a single invocation retain
that 450. With no restriction on density s=21, B=0 suffices.

For a given profile, accepted batches are within 1.10 of the
relaxation in one finite run when the cost through the last fill
is at least ten times the additive charge excluding initial transit.
For mixed batches allow 5% of lines in arbitrary rejections if that
charge is at most 4.5% of the running line price and all calls fit
the profile. No timing guarantee on short slices follows.

### Prospective transfer test: reflux

For a given file, offset and W, the critical spacing is the least
integral s in 2…21 meeting the buffered profile. Compute the least
peak by a forward scan. Include length and room requirements. No
passing spacing is possible below 904 lines under this profile.

Keep high-byte volume fixed. For 256 KiB, 4 MiB and 24 MiB, plant
one 96-byte accent per 64 tiles of 256 bytes, grouped into bursts of
1, 2, 4, 8 or 16 consecutive tiles; include a plain control. Also
test the literal unaligned 128 KiB example and a mixed 2 MiB stressor
with short irregular runs. Use ordinary pages, repeated buffers,
fifteen shuffled rounds, two launches in opposite case order. Allow a
warm-up per arm. Keep the Rust call boundary.

Test the extra physical hypothesis that the validator keeps pace
with plain sequential reads. Define the sequential price as the
better median user cycles per line of two single-front XOR loops.
Take the best of those and two-, four-, eight-front and hinted XOR
as the comparison price. Neither price is a proved hardware limit.
At W=256 and W=512 separately, score cells where the sequential
price is at least the critical spacing. Require nonempty sets,
multiplicative error at most 1.20 against the sequential price,
and at most 1.10 times the comparison price in each eligible cell
of both launches. Count sequential price disadvantages over 5%.
Use the full matrix, without eligibility filtering, for elapsed
time comparisons against validators (median same-round ratios
then geometric mean). This deliberately tests an extrapolation:
independent constant supply need not describe a real prefetcher,
and an integral spacing need not describe its measured rate.

### Unequal service

Compare ready batches against a different supply calendar C for the
rival, without altering the costs inside either model. Say the witness
sustains a:b if there exists K independent of n such that for each
batch length n some witness deadline t satisfies a·t ≤ b·d + K for
every rival deadline d. This comparison is with the relaxation itself.

On profiled valid calls, let V(n) count all input lines. Sustaining
a:b is equivalent to a bounded positive deficit of the two calendars:
a·A(V(n)) ≤ b·C(V(n)) + K′ for all n. Neither price must stabilize.
In particular, a persistent ratio above 1.10 cannot be repaired with
a one-time allowance in the 10:11 game.

For a finite weighted panel of profiled batches, let X be total
running cost at the witness spacings, Y its portion on valid calls,
D the total witness startup, potential and drain allowance, and Z
total rival price through the valid lines only. Weight all four by
the same nonnegative masses. A sufficient 10:11 test, with no
additive slack, is 40D ≤ X, 49X ≤ 50Y and 20Y ≤ 21Z. Any distribution
meeting the aggregate bounds qualifies. This test allows the clocks,
lengths, offsets and potential bounds to vary across batches.

### Release entries

Treat the four annotated entry points of the adaptive image as
one family of total implementations of the same slice contract.
A selector may choose any member for a legal entry without changing
the input state. It must enter at that symbol. Charge the trace of
the selected callee; a feature check, selection code, caller and
non-AVX2 fallback remain outside this boundary. For transfer of the
checkpoint price require equality of the sets of executed batch
traces at that symbol, including on malformed inputs.

### Matched-price control

Use the same valid 32 MiB input at address 65536 in both service
instances. Repeat the accent page above. Hold the issue bottleneck
at ten ticks per line with one seven-tick lane plus one of:

* ten channels, each held for the entire 100-tick transit;
* 32 channels, each held for the entire 320-tick transit.

Use the H12 release entry. In the first model test pointwise sustained
attainment and a 10000:10001 comparison for every nonempty ready batch.
In the second test a one-call separation by H28 against all H12
explicit-request schedules with 150 reorder entries. The service
examples test the effect of changing latency at fixed throughput;
neither is a fit to hardware.

### Sensitivity to the caller mix

A secondary analysis of the recorded `islands` panel, independent
of the original adoption gate. Use all 26 whole-array cases. Per
implementation and launch take the middle of the 15 elapsed times
in each case, divided by calls. Use the more expensive launch for
the candidate and the cheaper launch for each rival, independently
at every row. Retain exact rational nanoseconds; no pairing across
rounds in this calculation.

Let aᵢ and bᵢ be candidate and rival charges in a common unit. Test
p ∑wᵢaᵢ ≤ q ∑wᵢbᵢ at p:q = 1:1 and 20:19. Give the caller arbitrary
nonnegative integer weights subject only to lo·wᵢ ≤ hi·wⱼ for every
pair, 0 ≤ lo ≤ hi and hi > 0. Common scaling covers rational priors.
All priors are allowed at lo = 0. With L the sum of positive parts
of p·aᵢ − q·bᵢ, and G the sum of negative magnitudes, require

    hi·L ≤ lo·G.

This must characterize the whole weight region, in both directions.
The rejecting mix puts high weight on every loss and low weight
elsewhere. A passing test also covers every actual price table
bounded above on the candidate side and below on the rival side
by these quotes. Only the archived medians have been enclosed.
