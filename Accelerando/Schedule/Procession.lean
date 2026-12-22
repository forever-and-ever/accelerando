import Accelerando.Schedule.Spool
import Accelerando.Schedule.Batch
import Accelerando.Schedule.Relay

namespace Accelerando.Joint.Spool
open Scoreboard

variable {G R : Type} [DecidableEq G] [DecidableEq R] {cap : Supply R}
  {unit : R} {h width n : Nat} {row : Nat → Station.Tape Nat G R}
  {bank : Nat → Spool} {time : Nat → Nat}

/-- Attach each call's local keys to its slots in the global ring.
    No overlapping retirement budgets or private copies of the ports. -/
def Batch (bank : Nat → Spool) (cap : Supply R) (unit : R) (h width : Nat)
    (row : Nat → Station.Tape Nat G R) (n d : Nat) :=
  ∃ film : Nat → Tile G R,
    Retires straight unit h d width ((List.range n).flatMap film) ∧
    Joint.Batch cap (Station.tasks ∘ row) (plan ∘ film) (List.range n) d ∧
    ∀ i, i < n → path (film i) = Station.core (row i) ∧
      (bank i).Holds (Station.log (row i) (plan (film i)))

private theorem parade {film : Nat → Tile G R}
    (step : ∀ i, i < n → time i ≤ time (i+1) ∧ Strip cap h (time i) (time (i+1)) (film i)
      ∧ Bounded unit h (time (i+1)+h) (film i)) :
    Strip cap h (time 0) (time n) ((List.range n).flatMap film) ∧
      Bounded unit h (time n+h) ((List.range n).flatMap film) := by
  induction n with
  | zero =>
    exact ⟨⟨⟨Nat.le_refl _,fun _ => Nat.le_refl _⟩,by simp [Dwell],
      fun _ _ => Nat.zero_le _,by simp [Cadence.Immediate,plan],by simp [Done,plan]⟩,
      ⟨rfl,by simp⟩⟩
  | succ n ih =>
    obtain ⟨x,y⟩ := ih fun i hi => step i (by omega)
    obtain ⟨le,ok,closed⟩ := step n (by omega)
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    exact ⟨x.append ok le,y.append closed (by omega)⟩

theorem procession (rate : ∀ t, cap unit t ≤ width)
    (step : ∀ i, i < n → (bank i).Segment cap unit h (row i) (time i) (time (i+1))) :
    Batch bank cap unit h width row n (time n+h) := by
  classical
  let film : Nat → Tile G R := fun i => if hi : i < n then (step i hi).2.choose else []
  have billed (i : Nat) (hi : i < n) : ∃ io, Station.Receipt (row i) (film i) io ∧
      (bank i).Holds io ∧ Strip cap h (time i) (time (i+1)) (film i) ∧
      Bounded unit h (time (i+1)+h) (film i) := by
    rw [show film i = _ from dif_pos hi]
    exact (step i hi).2.choose_spec
  obtain ⟨ok,closed⟩ := parade (film:=film) (n:=n) (time:=time) (cap:=cap)
      (unit:=unit) (h:=h) fun i hi => by
    obtain ⟨_,_,_,paid⟩ := billed i hi
    exact ⟨(step i hi).1,paid⟩
  have join : (List.range n).flatMap (plan ∘ film) = plan ((List.range n).flatMap film) := by
    simp only [plan,List.flatMap_assoc,Function.comp_def]
  refine ⟨film,reclaimBundles ok.quick straight (ok.order.retirement 0) closed rate ok.paid,
    ⟨?_,join.symm ▸ ok.paid,?_⟩,?_⟩
  · intro i hi
    obtain ⟨_,⟨eq,_⟩,_,localPlan,_⟩ := billed i (List.mem_range.mp hi)
    refine ⟨by simp,?_,localPlan.paid⟩
    rw [Function.comp_apply,Station.tasks,← eq]
    exact (localPlan.order.weaken (s:=empty 0) ⟨Nat.zero_le _,fun _ => Nat.zero_le _⟩).placed
  · rw [join]
    exact fun v mem => Nat.le_trans (ok.drain v mem) (Nat.le_add_right ..)
  intro i hi
  obtain ⟨_,⟨path,rfl⟩,holds,_,_⟩ := billed i hi
  exact ⟨path,holds⟩

end Accelerando.Joint.Spool
