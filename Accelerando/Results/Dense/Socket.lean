import Accelerando.Results.Dense.Fork
import Accelerando.Results.Dense.Launch
import Accelerando.Schedule.Rail

namespace Accelerando.Dense.Fork
open Joint V3.Weave
open Strip (Order)

/-- Header, followed by the entire dispatch and execution of an
    arbitrarily permuted body. These are absolute placements. -/
def stage : Gate → Mark V3.Unit
  | .first | .second | .go => ⟨0,⟨3,V3.route 1 [.branch]⟩⟩
  | _ => ⟨0,⟨0,V3.route 1 [.simple]⟩⟩

def arming (a : Nat) := Mark.shift (beginAt a) ∘ stage
def body (seq : Order) (φ : Phase) (a : Nat) := Mark.shift 1 ∘ Strip.placement seq φ a
def marks (seq : Order) (φ : Phase) (a : Nat) : Label → Mark V3.Unit :=
  Sum.elim (arming a) (body seq φ a)

def ticket (seq : Order) (φ : Phase) (n : Nat) : Rail.Ticket V3.Unit :=
  ⟨n,fun a => (combined seq φ n).frame.plan (marks seq φ a)⟩

theorem gate : header.frame.Slice stage 0 4 := by
  refine ⟨⟨?_,?_,?_⟩,fun _ _ => Nat.zero_le _,?_⟩
  · decide +kernel
  · intro i _
    cases i <;> simp [Frame.Active,Stream.frame,header,stage,V3.routes,V3.dispatch,
      V3.route,Beat.bill,Beat.due,Beat.setup,V3.loads,V3.stores]
  · intro i _
    cases i <;> simp [Frame.Ready,Stream.frame,header,stage,V3.route,V3.lag,Slot.finish]
  decide +kernel

variable {seq : Order} {n : Nat}

theorem live (h : seq.Perm sweep) (φ : Phase) (n a : Nat) :
    (stream φ n seq).frame.Slice (body seq φ a) (1+beginAt a) (response n+5) := by
  apply Frame.Slice.shift
  refine window h φ n a 5 _ (Strip.safe h _ _ _) ?_ ?_
  · rintro ⟨p,v⟩
    simp only [Strip.placement,retime,Strip.gate,beginAt]
    omega
  intro i
  simp only [Strip.placement,retime,Slot.finish,Slot.delay,Nat.add_assoc]

theorem delay (h : seq.Perm sweep) (φ : Phase) (n a : Nat) :
    (combined seq φ n).frame.Slice (marks seq φ a) (beginAt a) (response n+6) := by
  rw [combined,Stream.frame_splice]
  have ready := live h φ n a
  apply Frame.Slice.splice ((gate.shift (beginAt a)).enclose (by omega) (by omega))
    (ready.enclose (by omega) (by omega))
  intro i _ j hj
  have wait := ready.starts j hj
  have arrival : (arming a i).enter = beginAt a := by cases i <;> rfl
  exact Nat.le_trans (Nat.le_of_eq arrival) (Nat.le_trans (Nat.le_add_left ..) wait)

theorem lifetime (h : seq.Perm sweep) (φ : Phase) (n a : Nat) :
    (combined seq φ n).frame.Resides (marks seq φ a) 58 := by
  rw [combined,Stream.frame_splice]
  have brief : header.frame.Resides stage 58 := by
    intro i _
    cases i <;> decide
  exact (brief.shift (beginAt a)).splice ((Strip.lifetime h φ n a).shift 1)

end Accelerando.Dense.Fork
