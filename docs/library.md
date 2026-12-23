# Building on Accelerando

Add a pinned Git dependency to `lakefile.toml` and `import Accelerando`.
Use the same [Lean toolchain](../lean-toolchain).

```toml
[[require]]
name = "accelerando"
git = "https://github.com/forever-and-ever/accelerando.git"
rev = "<verified commit>"
```

## What survives a port

| Changes | Reuse | Discharge again |
|---|---|---|
| Microarchitecture | Specification, input sensitivity, ISA execution | Projection to transfers, price and capacity |
| ISA | Specification, sensitivity and accounting interface | Decode, safe execution, projection and target |
| Algorithm | ISA fragment, target and general laws | Specification, lower bound, witness and replacement contract |

## Certify a function

1. Define the [contract](../Accelerando/Core/Contract.lean) before
   choosing a witness. `Contract.observing pre expect observe` compares
   a caller's expected observation with the actual exit. For a register
   return, compare the result bits and frame, then use
   [`ABI.protect`](../Accelerando/Core/Calling.lean) to add preserved
   registers, stack and continuation. If only memory holds the result,
   `abi.function` lifts the payload contract. For a register return,
   `abi.prepare` carries the result and return obligations to the epilogue.
   `abi.release` preserves the result projection; `abi.returning` joins
   the traces without requiring a fixed path.
2. Give the full behavior, including failure on any unsafe, missing or
   divergent path. `Implements` requires a return, rules out every failure
   and checks **all** returns. Use `Behavior.graph` only for a deterministic
   partial execution. `Implements.seq` checks the intermediate contract and
   joins traces before pricing. `Uniform` adds one fixed trace where justified.
3. Choose the competitor class and its bridge. An
   [`Experiment`](../Accelerando/Bounds/Experiment.lean) varies legal
   entries and extracts an answer. `Replay` means agreement on observations
   within a run's budget permits the same answer. A [`Basis`](../Accelerando/Bounds/Basis.lean)
   identifies the least determining set. Pair independent bases only if
   the caller can see both answers on **one** execution.
4. Derive replay from operations. [`Store.Machine`](../Accelerando/Bounds/Store.lean)
   permits arbitrary private state and branching. Charge each access
   locally. [`Port.replay`](../Accelerando/Bounds/Port.lean) handles
   read-after-write, overwritten inputs and the final patch. The
   [spill example](../Accelerando/Results/Raid5/Spill.lean) reloads
   scratch, skips redundant writes and reads the AMD64 return address
   from memory. It instantiates both ABI adapters in the relaxation.
5. Prove [`WorstCertified contract admit price witness L U`](../Accelerando/Core/Worst.lean).
   The witness must be correct and admitted. Every legal witness trace
   costs at most U. Each correct admitted rival has **some** legal trace
   costing at least L. `WorstOptimal` sets L = U. Use `strengthen` for
   a pointwise higher price that preserves the upper bound.
6. Bind the complete function bytes, including cleanup and return, to the
   execution in the theorem. [`Simulates.transport`](../Accelerando/Core/Substitution.lean)
   replaces an abstract implementation by one preserving totality,
   observations and priced traces. See [SAD](../examples/sad/) for a
   data-dependent trace and [FunctionSeal](../tools/FunctionSeal.lean)
   for the exact typed endpoint.

The `replacement` theorem in each function receipt is independent of
admission or cost. Given another implementation of the same contract,
it proves both return safely and agree on every caller observation.
It does not show that a particular library version or call site meets
that contract.

Replay is a relaxation. For a correct program with a known least
determining set, the replay test alone can be equivalent to the desired
read count. Do not assume it to justify a physical lower bound. Supply a
[transfer argument](../Accelerando/Results/Raid5/Transfer.lean) from
local access and projection laws. An ISA adapter still owes a complete,
faithful execution, including all permitted instructions, helpers, implicit
operands, permissions and unmodeled state. A checked witness decoder
does not discharge those obligations for arbitrary competitors.

## Variable paths

[`ProfileOptimal`](../Accelerando/Core/Worst.lean) minimizes the worst
cost separately at each realized index. Its floor supplies a caller
with that index for every admitted rival. Correctness remains universal:
never put the answer in a rival’s precondition.

The [JSON certificate](../Accelerando/Results/Json/Optimal.lean) indexes
by length and first hit. The [sweep](../Accelerando/Specs/Sweep.lean)
proves coverage and a tight window count for any width and predicate.
The [decoder](../Accelerando/ISA/X86/Block.lean) resolves operands and PC
targets. [Execution](../Accelerando/ISA/X86/Vector.lean) emits addresses
at the loads. [`ISA.traced`](../Accelerando/ISA/Symbol.lean) binds
the result and the log to the same path. A different ISA can reuse
the sweep; an aligned-transfer model needs a different attainment proof.

For a [scan region](../Accelerando/Specs/ScanRegion.lean), specify the
registers carrying a slice and the projection that must survive it.
`Region.certify` turns a decoded tight covering of the determining prefix
into optimality against arbitrary paid readers. The [inline JSON
proof](../Accelerando/Results/Json/Inline.lean) uses this rule without an
ABI return. Both x86 witnesses instantiate the same `maskedPrefix` lemma
with different registers. The linker records the inline ranges in a
non-allocated section so a verifier can compare every live copy with the
proved bytes.

## Certify a region

[Core](../Accelerando/Core) separates the verified implementation from
the competitor class. `Certified realizes eligible price code L U` gives
one realized, eligible, fixed trace costing U and a floor L on every
eligible trace. `Optimal` sets L = U. The price domain needs only a
comparison. The cycle lemmas specialize to natural numbers.

In [RAID-5](../Accelerando/Results/Raid5/Zen2.lean), `Realizes` requires
a unique path and result on every input. `Eligible` accepts a relaxation
of all terminating, correct adaptive readers. `Certified.excludes` takes
the explicit `Refines` bridge from a competitor semantics. For example:

```lean
import Accelerando

open Accelerando

example {S : Type} (step : S → Adaptive.Action S Nat Raid5.Octet Raid5.Page Op 32)
    {s : S} {tr : List Op}
    (ok : Adaptive.Solves (fun x : Raid5.Memory => x) Raid5.answer Op.reads step s)
    (ran : Adaptive.Runs (fun x : Raid5.Memory => x) Op.reads step s tr) :
    256 ≤ Zen2.HotV4.price tr :=
  Raid5.optimalV4.excludes (Raid5.adaptive step) ok ran
```

[Observation](../Accelerando/Bounds/Observation.lean) never mentions a
processor. A determining transcript contains every essential observation.
The keys can be bytes, sectors or another projection. Choose keys before
counting: a misaligned block spanning 129 sectors has a different floor
from 4,096 freely grouped byte probes. [Adaptive](../Accelerando/Bounds/Adaptive.lean)
proves replay even when the next addresses depend on all prior answers.
[Write](../Accelerando/Bounds/Write.lean) counts changed output positions
using a frame condition. Its RAID-5 floor is 128 cycles **on a hard initial
state**; the read floor applies on every input.

The [AArch64 proof](../Accelerando/Results/Raid5/Arm.lean) and
[x86-64 proof](../Accelerando/Results/Raid5/Witness.lean) use
[`ISA.Loop.countdown`](../Accelerando/ISA/Loop.lean). Index the invariant
by iterations remaining. One safe step must restore the invariant at
the predecessor and exit exactly on zero. The loop theorem supplies
termination and the exact trip count. [`Raid5.certifyReads`](../Accelerando/Results/Raid5/Bounds.lean)
then takes the realized trace, its read count, the target capacity law
and equality of price and floor. Only the transfer width and rate change
in the lower-bound calculation: 32 × 2 on Zen 2, 16 × 3 on Neoverse V3 hot-v1.

## Prove a sustained rate

A [`Slope`](../Accelerando/Core/Slope.lean) certificate with work P,
rate Q, fill F and burst B proves three things at every batch size n:
a witness deadline t with Qt ≤ nP+F, inclusion in the rival game,
and Qd+B ≥ nP for every rival deadline d. The additive terms do not
grow with n. This excludes even a faster subsequence with bounded
startup. To compare unequal clocks, `Sustains.prices` reduces the
question to bounded cumulative price difference.

1. [Expose](../Accelerando/Bounds/Exposure.lean) the initial cells an
   interleaved execution can read before overwrite. Discharge
   `Port.replays` by showing that each live cell is constant or
   determined by a paid observation, with no input advice at entry
   or hidden return channel. The same proof feeds a
   [slot](../Accelerando/Bounds/Chute.lean),
   [reservation](../Accelerando/Bounds/Sluice.lean) or
   [cumulative](../Accelerando/Bounds/Intake.lean) price.
2. Check the core and service plan together. For buffered inputs,
   use [`Spool`](../Accelerando/Schedule/Spool.lean) to check demand
   issue between fill and eviction. Translate each permitted step
   into a work charge and funding. [`Move.bursts`](../Accelerando/Core/Valuation.lean)
   turns the global bound on every path into one local potential
   inequality per step. See the [UTF-8 scan](utf8.md).
3. To claim causality, generate the plan from past observations.
   [`Cutover`](../Accelerando/Schedule/Cutover.lean) changes the
   command stream on a resolved failure; [the controller proof](../Accelerando/Results/Utf8/Brake/Tight.lean)
   connects commands, launches and speculative execution.
4. For mixtures, bound each witness from above and its rival from
   below in the same units with [`Invoice`](../Accelerando/Core/Invoice.lean).
   [`Robust.exact`](../Accelerando/Core/Robust.lean) finds the sharp
   frequency spread for a ratio of sums. `Robust.covered` transfers
   a win on the conservative bills to the actual times they enclose.

## Prove a joint floor

Independent worst cases cannot be added. Find **one execution** on
which both demands are mandatory. [`Wide.hardTraffic`](../Accelerando/Results/Raid5/Neoverse.lean)
does this on a zero stripe with a nonzero destination. [`Patch`](../Accelerando/Bounds/Patch.lean)
handles an adversary who can read the destination and leave some bytes
alone. In this case the [per-call bound](../Accelerando/Results/Raid5/Contact.lean)
is on reads and **total** traffic.

[`LeastWork`](../Accelerando/Bounds/LeastWork.lean) certifies simultaneous
minima and lifts them through any monotone price. [`Shared.bound`](../Accelerando/Models/Shared.lean)
prices two demands on a common resource, rounding only once.
[`Shared.optimal`](../Accelerando/Bounds/Attainment.lean) takes a trace
projection, a lower bound on each demand, a service-row inequality
and a witness hitting it. This is enough even if the rest of the clock
changes and neither revision dominates the other. See the
[Neoverse certificate](../Accelerando/Results/Raid5/Rendezvous.lean).

## Count combining operations

For a fixed acyclic computation, use [`FanIn.Circuit`](../Accelerando/Bounds/Circuit.lean).
A gate can compute any function of up to d earlier wires. Wires can
feed many gates, including gates for other outputs. For each output
identify distinct essential source keys. Tag each counted key with
its output so it cannot be charged twice.

`Circuit.feasible` reduces this to [pooling](../Accelerando/Bounds/Combine.lean).
With n essential keys per output, sum n − 1 (truncated at zero) for
binary gates or ⌊n/2⌋ for ternary gates. The two bounds are exact
for pooling. A concrete circuit still has to compute the answer.
For example, with four keys per group:

```lean
import Accelerando

open Accelerando FanIn

example {groups : List Nat} {budget : Nat} (distinct : groups.Nodup)
    (plan : Feasible 3 groups (fun _ => 4) budget) :
    groups.length * 2 ≤ budget := by
  simpa [demand, List.map_const'] using (ternary_iff distinct).mp plan
```

Do not count machine instructions until the source width, implicit
operands, control dependencies and gates per instruction are justified.

## Construct a target

Translate the ISA trace to [operations](../Accelerando/Models/Trace.lean)
in a target adapter. Define the sector width, charge implicit accesses,
and identify register and memory values used by subsequent instructions.
A value and the instruction that produced it need not become ready together.

[Flow.Profile](../Accelerando/Models/Flow.lean) composes these choices:

| Primitive | Supply per target |
|---|---|
| `Resource` | Event units and units/cycle. Scale both for fractional rates. |
| `Packing` | Total and restricted widths, restricted class, fusible neighbors |
| `Gate.ordered` | Predicate, extra history entries and positive depth for in-order release |
| `Gate.pooled` | Predicate and positive capacity for out-of-order reuse |
| `Timing` | Address-to-load, forwarding, execution and result lag |
| [`Recent`](../Accelerando/Models/Recent.lean) | History depth and key; [`conflicts`](../Accelerando/Models/Contention.lean) accepts a relation instead of equality |
| [`Profile.blend`](../Accelerando/Models/Contention.lean) | Independent and joint limits on service and dependency progress |
| [`Profile.observe`](../Accelerando/Models/Rendezvous.lean) | Charges on schedule transitions, without changing any completion time |
| `ExitPolicy` | Trip horizon, optional predictable exits and penalty |

Place each gate at release or execution start. Initialize the window or
pool with `free` equal to capacity and empty history. [Window.fifo and
Pending.blocked](../Accelerando/Models/GateLaws.lean) prove what blocks
each gate, including ties. `Profile.covers` lifts each resource row to a
price inequality. `Resource.unscale` turns scaled units into a capacity law.
For **any** profile containing a dedicated read row:

```lean
import Accelerando

open Accelerando

example (p : Flow.Profile) (rate : Nat) (pos : 0 < rate)
    (member : (⟨Op.reads, rate, pos⟩ : Resource Op) ∈ p.resources)
    (tr : List Op) (ok : Raid5.Eligible tr) :
    pressure 16384 (32 * rate) ≤ p.price tr := by
  have law : Capacity Op.reads p.price rate :=
    fun t => Nat.le_trans (Resource.capacity ⟨Op.reads, rate, pos⟩ t)
      (Nat.mul_le_mul_left rate (p.covers member t))
  exact Raid5.readFloor law (Nat.mul_pos (by decide) pos) ok
```

A new transfer width changes `Eligible`. Use `Raid5.readFloor` with the
new accounting proof; do not inherit the witness's one-transfer-per-load
projection by changing the bandwidth number.

## Transfer a proof

[Zen2.Pipeline](../Accelerando/Models/Zen2/Pipeline.lean) proves equality
of the reusable evaluator and the frozen v2–v4 clocks on **all** traces.
The measurement replay runs that evaluator. The instances demonstrate
architecture, not portable numerical constants.

For a pointwise stronger price use `Certified.strengthen`. For one
additional bottleneck use `Certified.addConstraint`; show it fits the
witness budget. These transfer v2 → v3 → v4. The v1 → v2 change removed
constraints, so it required a fresh price calculation and read law.

## Keep the inputs to the price

[`Tariff`](../Accelerando/Models/Tariff.lean) carries an executable
price, a work vector and a proof that using no more of every coordinate
cannot increase the price. Start with `count`. Compose with `add`,
`peak` or `joint`; `atRate` retains demand before rounding.
`Tariff.pipeline` and `Tariff.blend` expose existing clocks this way.
The [adapters](../Accelerando/Validation/Profiles.lean) prove price
equality on all traces. Both Neoverse cores share one work vector.

[`NoMore.iff_all`](../Accelerando/Bounds/Order.lean) characterizes
exactly which comparisons every monotone price must respect. To
include input sensitivity use (input, resource) as the coordinate.
`frontier.covers` lets a search discard dominated candidates without
losing the best attainable monotone price. Keep the raw measurements:
a discarded candidate can still win on silicon.

## Decide which features to add

Run `bin/accelerando distinguish raid5`. [Validation.feasible_iff](../Accelerando/Validation/Collision.lean)
characterizes finite-sample feasibility for **any** feature map and
rational tolerance p/q. In each feature class, compare q² times its
largest measurement to p² times its smallest. If the former exceeds the
latter, no predictor on those features fits. Otherwise q/p times each
class maximum is a feasible rational prediction. This is a diagnostic
for lost information, not a prescription to memorize class maxima.

For a clock that must respect a preorder, use
[`Validation.monotone_iff`](../Accelerando/Validation/Collision.lean).
Take the maximum over all measured predecessors, including ties.
The same squared-tolerance test is necessary and sufficient. For
example, if inserting unused work cannot reduce the predicted price,
yet a padded binary takes less than 1/1.07² times as long as the
original, no such clock fits both within 1.07×. The [AV1
controls](../evidence/prep/cut.md) exhibit this on both clocks.

The CLI groups traces and computes medians outside Lean. It asks the
kernel to check the exact incompatible-interval arithmetic for the
resulting pairs. The Neoverse replay also verifies equality of the
address-blind operation sequences in Lean. Run `bin/accelerando distinguish
raid5 --target neoverse-v3` for both chips and the
[no-refit interventions](../evidence/aarch64/ablation.tsv).

## Break a price tie

Use [`prioritize`](../Accelerando/Core/LexCost.lean) for a strict
hierarchy of costs. `minima (prioritize price instructions) candidates`
keeps all cheapest candidates with the fewest executed instructions.
`mem_prioritize` proves this is equivalent to filtering twice. A single
cycle wins over any instruction saving.

For a proof over all competitors, `Certified.lex_iff` splits the job:
prove the time optimum c, then certify instruction bounds on the
eligible traces priced exactly c. The latter certificate must exhibit
a trace of the same implementation at c. Keep its lower and upper
counts separate until they meet. The traffic relaxation alone does
not justify an architectural instruction count. For variable paths use
`WorstCertified.lex_iff`: bound instructions on the paths at the worst
price, not on an unrelated longest execution.

## Audit the choice of implementation

The same commands report worst slowdowns per target. See every launch
for [Zen 2](../evidence/ranking.tsv) and [Neoverse](../evidence/aarch64/ranking.tsv).
The factor is slower/faster in median cycles for equal-size batches.
Each row maximizes time(a)/time(b) within one launch:

| Order | Compare a against b when |
|---|---|
| `ties` | Both have the lowest predicted price in the launch |
| `choice` | a has the lowest predicted price |
| `frontier` | a is an undominated member of that cheapest class |
| `instructions` | a executes the fewest instructions among the cheapest |
| `shortlist` | a is undominated among those instruction minima |
| `clock` | a costs no more under the clock |
| `transfers` | a has no more reads and no more writes |
| `profile` | a uses no more of any recorded work coordinate |

[Ranking](../Accelerando/Validation/Ranking.lean) uses exact ratios.
`worst_spec` proves the pair returned by `worst` attains the maximum.
A dash means no slowdown. The `work` column compares the
slower member's full profile to the faster one's:

- **Higher** or **mixed**: changing the price can separate this pair.
- **Lower** or **equal**: no monotone repricing of these coordinates
  can rank this pair correctly. For example, `quartlong` and `adjacent`
  have equal profiles on `g4-address` but differ by a factor of 1.1124.

For a tolerance p/q, `rankable_iff` tells whether a monotone score
exists on the sample. Use `inversions` for the full list
of obstructions. By `repair_iff`, an added count must be strictly
higher on the slower member of every obstruction. Recheck the price
on fresh data: feasibility gives no forecast.

To audit another target, run `lake env lean --run tools/Rank.lean FILE`
after `lake build`. Supply one JSON object per line with a launch
`label` and a nonempty array of `entries`. Each entry needs a unique
`name`, positive measured `ticks`, predicted `price` and a same-width
`work` array beginning with reads and writes. Use natural numbers
and one workload per launch. Set the optional launch field
`instructionIndex` to the zero-based position of the dynamic instruction
count in `work` (2 for the archives) to enable the two tie-break rows.
Use decoded counts, not the number of model events: one post-indexed
load can generate separate transfer and pointer-update events.

The tool checks that the price respects the work order on those
entries. It emits the first seven columns of the linked tables.
Use single-line, tab-free names and labels.

Even uniform time estimates within a factor e allow a loss of e²
when choosing the minimum (`Ranked.ofFits`). To transfer a work
certificate to elapsed time instead, [`Certified.competitive`](../Accelerando/Core/Refinement.lean)
requires a service bound for every correct competitor and a separate
upper bound on the witness, under the same workload and statistic.
For functions, `WorstCertified.competitive` needs service on **all**
legal rival runs. A warm median cannot stand in for that premise.
