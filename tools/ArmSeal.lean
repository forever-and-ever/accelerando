import Accelerando
import Accelerando.Models.AArch64

open Accelerando AArch64 NeoverseV3 Raid5.Arm

#print axioms Raid5.Arm.optimalV1
#print axioms Raid5.Arm.outputV1
#print axioms Raid5.Arm.adaptive
#print axioms Raid5.Arm.correct
#print axioms Raid5.accounted_iff
#print axioms NeoverseV3.HotV1.readLaw
#print axioms NeoverseV3.HotV1.writeLaw

def endpoint {cycles : Nat} (_ : Optimal Realizes Eligible HotV1.price image cycles) := cycles

def writeMinimum {cycles : Nat} (_ : ∀ tr, HardWrite tr → cycles ≤ HotV1.price tr) := cycles

#eval IO.println s!"{endpoint optimalV1} {writeMinimum outputV1}"

def prices (regions : List (List Nat)) : IO Unit := do
  for bytes in regions do
    let some p := program bytes | throw (IO.userError "unrecognized AArch64 loop")
    let some checked := lower p.path | throw (IO.userError "unsafe AArch64 control")
    let ops := checked.ops
    let model := HotV1.profile.forecast ops
    let fields := [ops.length, demand Op.reads ops, demand Op.writes ops, model.cycles, model.span]
    IO.println (String.intercalate " " (fields.map toString))
