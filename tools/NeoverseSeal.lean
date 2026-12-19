import Accelerando

open Accelerando AArch64 Raid5.Arm.Wide

#print axioms Raid5.Arm.Wide.optimalV3
#print axioms Raid5.Arm.Wide.optimalV2
#print axioms Raid5.Arm.Wide.correct
#print axioms Raid5.Arm.Wide.checked
#print axioms Raid5.Arm.Wide.hardRun
#print axioms Raid5.traffic_iff
#print axioms Shared.bound
#print axioms Recent.next
#print axioms overlap_le
#print axioms AArch64.lower_safe
#print axioms Validation.incompatible

def bound {c : Neoverse.Core} {n : Nat}
    (_ : Optimal Realizes Eligible (Neoverse.price c) image n) := n

#eval IO.println s!"{bound optimalV3} {bound optimalV2}"

def observe (bytes : List Nat) : IO Trace := do
  let some p := program bytes | throw (IO.userError "unrecognized A64 loop")
  let some t := lower p.path | throw (IO.userError "unsafe A64 loop")
  return t

def score (bytes : List Nat) : IO Unit := do
  let t ← observe bytes
  let a := Neoverse.forecast Neoverse.v3 t
  let b := Neoverse.forecast Neoverse.v2 t
  let fields := [t.ops.length, demand Op.reads t.ops, demand Op.writes t.ops,
    a.hits, a.depth, a.span, a.service, b.service, a.cycles, b.cycles]
  IO.println (String.intercalate " " (fields.map toString))

set_option maxRecDepth 100000
set_option maxHeartbeats 9000000
