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
#print axioms Raid5.Arm.Wide.Local.optimalV3
#print axioms Raid5.Arm.Wide.Local.optimalV2
#print axioms Raid5.Arm.Wide.hardTraffic
#print axioms AArch64.readKeys_length
#print axioms Recent.step
#print axioms Flow.Profile.blend_covers
#print axioms Neoverse.previous

def bound {T : Type} {real : List Nat → T → Prop} {elig : T → Prop}
    {clock : T → Nat} {n : Nat} (_ : Optimal real elig clock image n) := n

#eval IO.println s!"{bound optimalV3} {bound optimalV2} {bound Local.optimalV3} {bound Local.optimalV2}"

def observe (bytes : List Nat) : IO Footprint := do
  let some p := program bytes | throw (IO.userError "unrecognized A64 loop")
  let some t := footprint p.path | throw (IO.userError "unsafe A64 loop")
  return t

open Neoverse

def score (t : Footprint) (instructions : Nat) : IO Unit := do
  if t.loads.length != demand Op.reads t.ops || t.stores.length != demand Op.writes t.ops then
    throw (IO.userError "transfer history disagrees with decoded operations")
  let a := forecast v3 t.toTrace
  let b := forecast v2 t.toTrace
  let fields := [instructions, demand Op.reads t.ops, demand Op.writes t.ops,
    a.hits, a.depth, a.span, a.service, b.service, a.cycles, b.cycles,
    Recent.count 1 t.stores, Recent.count 6 t.stores, Locality.aliases t,
    Locality.vectors t, Locality.price v3 t, Locality.price v2 t]
  IO.println (String.intercalate " " (fields.map toString))

def analyze (bytes : List Nat) : IO Unit := do
  if let some (t, count) := Counted.project bytes then score t count
  else
    let t ← observe bytes
    score t t.ops.length

set_option maxRecDepth 100000
set_option maxHeartbeats 9000000
