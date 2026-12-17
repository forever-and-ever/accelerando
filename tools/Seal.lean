import Accelerando

open Accelerando Raid5 Zen2

#print axioms Raid5.optimalV1
#print axioms Raid5.optimalV2
#print axioms Raid5.optimalV3
#print axioms Raid5.optimalV4
#print axioms Raid5.outputV1
#print axioms Raid5.outputV2
#print axioms Raid5.outputV3
#print axioms Raid5.outputV4
#print axioms Raid5.adaptive
#print axioms Raid5.portable
#print axioms Zen2.Pipeline.hotV2
#print axioms Zen2.Pipeline.hotV3
#print axioms Zen2.Pipeline.hotV4
#print axioms Window.fifo
#print axioms Pending.blocked
#print axioms Validation.collision
#print axioms Validation.feasible_iff
#print axioms Validation.incompatible
#print axioms Certified.excludes
#print axioms Certified.addConstraint

def endpoint (price : List Op → Nat) {cycles : Nat}
    (_ : Optimal Realizes Eligible price image cycles) : Nat := cycles

def writeMinimum (price : List Op → Nat) {cycles : Nat}
    (_ : ∀ tr, HardWrite tr → cycles ≤ price tr) : Nat := cycles

#eval do
  let a := HotV1.measure Raid5.trace
  let b := HotV2.measure Raid5.trace
  let c := HotV3.weighted 2 Raid5.trace
  let d := HotV4.measure Raid5.trace
  let fields := [a.issued, a.loads, a.stores, endpoint HotV1.price optimalV1, a.span,
    endpoint HotV2.price optimalV2, b.span, endpoint HotV3.price optimalV3, max b.span c.span,
    endpoint HotV4.price optimalV4, max (max b.span c.span) d.span,
    writeMinimum HotV1.price outputV1, writeMinimum HotV2.price outputV2,
    writeMinimum HotV3.price outputV3, writeMinimum HotV4.price outputV4]
  IO.println <| String.intercalate " " (fields.map toString)
