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

## Decide which features to add

Run `bin/accelerando distinguish raid5`. [Validation.feasible_iff](../Accelerando/Validation/Collision.lean)
characterizes finite-sample feasibility for **any** feature map and
rational tolerance p/q. In each feature class, compare q² times its
largest measurement to p² times its smallest. If the former exceeds the
latter, no predictor on those features fits. Otherwise q/p times each
class maximum is a feasible rational prediction. This is a diagnostic
for lost information, not a prescription to memorize class maxima.

The CLI groups traces and computes medians outside Lean. It asks the
kernel to check the exact incompatible-interval arithmetic for the
resulting pairs. The Neoverse replay also verifies equality of the
address-blind operation sequences in Lean. Run `bin/accelerando distinguish
raid5 --target neoverse-v3` for both chips and the
[no-refit interventions](../evidence/aarch64/ablation.tsv).
