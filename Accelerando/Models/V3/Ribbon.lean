import Accelerando.Models.V3.Weave
import Accelerando.Schedule.Ribbon

namespace Accelerando.V3.Rename
open Joint

def width : Form → Nat
  | .choice | .ret => 8
  | .pair | .single | .wide => 5
  | _ => 3

def gap : V3.Unit → Nat
  | .dispatch => 3
  | .loadsIn => 5
  | .branchesIn => 8
  | _ => 0

def pack {I : Type} (op : I → Form) : Ribbon I V3.Unit :=
  ⟨30, fun i => width (op i),fun i => V3.dispatch (op i)⟩

theorem accounts (f : Form) : ∀ d ∈ (V3.dispatch f).uses, gap d.unit > 0 ∧ d.tick = 0 := by
  cases f <;> decide +kernel

private theorem reservation (f : Form) (r : V3.Unit) (t : Nat) :
    load ((⟨0,V3.dispatch f⟩ : Slot V3.Unit).draws .single) r t ≤
      if 0 < gap r ∧ gap r ≤ width f ∧ t = 0 then 1 else 0 := by
  cases t with
  | zero =>
    cases r with
    | bank i => cases f <;>
        simp [load,demand,Slot.draws,dispatch,gap,Workload.phase,route]
    | _ => cases f <;> decide
  | succ t =>
    cases f <;> simp [load,demand,Slot.draws,dispatch,Workload.phase,route]

theorem budget {I : Type} [DecidableEq I] (op : I → Form) :
    (pack op).Budget (Packets.supply .ports) gap := by
  refine ⟨show 0 < 30 by decide,?_,fun x r t => reservation (op x) r t⟩
  intro r
  cases r <;> simp [gap,pack,Packets.supply,rate]

end Accelerando.V3.Rename
