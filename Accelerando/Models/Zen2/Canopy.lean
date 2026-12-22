import Accelerando.Models.Zen2.Weir
import Accelerando.Schedule.Shrink

namespace Accelerando.Zen2.Weir
open Joint Joint.Scoreboard X86.Vex

abbrev Script := List (Instruction Reg Port)

/-- A conservative alignment mask. The schedule must survive charging
    two load slots and the split latency on every masked access. -/
def canopy (split : Bool) (ops : List Op) : Script :=
  Station.core (ops.flatMap fun op => decode op split .quiet)

theorem canopy_append (cut : Bool) (xs ys : List Op) :
    canopy cut (xs++ys) = canopy cut xs ++ canopy cut ys := by
  simp [canopy,Station.core]

private theorem narrow (f : Route Port) (s d : List Reg) :
    Instruction.Shrink ⟨f,read false,s,d⟩ ⟨f,read true,s,d⟩ := by
  refine ⟨rfl,rfl,fun _ h => h,by exact (by decide : 5 ≤ 7),?_,fun _ => by exact (by decide : clear (read false)),fun _ => ?_⟩
  · intro a r t
    simp [Slot.draws,Workload.phase,load,demand,read,unit]
    split <;> split <;> omega
  simp [read,unit]

theorem covered {actual cut : Bool} (o : Op) (tag : Probe Nat) (allowed : actual → cut) :
    Along Instruction.Shrink (Station.core (decode o actual tag))
      (Station.core (decode o cut .quiet)) := by
  have same : Station.core (decode o actual tag) = Station.core (decode o actual .quiet) := by
    cases o <;> rfl
  rw [same]
  by_cases eq : actual = cut
  · exact eq ▸ Instruction.Shrink.same _
  have a : actual = false := by
    by_cases h : actual = true
    · exact (eq (h.trans (allowed h).symm)).elim
    exact Bool.eq_false_iff.mpr h
  have c : cut = true := by cases cut; exact (eq a).elim; rfl
  rw [a,c]
  cases o
  case load => exact .cons (narrow ..) .nil
  case memory => exact .cons (narrow ..) (Instruction.Shrink.same _)
  case subtract => exact .cons (narrow ..) (Instruction.Shrink.same _)
  all_goals exact Instruction.Shrink.same _

theorem roof {cut : Bool} (b : Nat) (tr : List Event)
    (ok : ∀ e ∈ tr, splitAt e.touch → cut) :
    Along Instruction.Shrink (Station.core (tape b tr)) (canopy cut (tr.map Event.op)) := by
  induction tr with
  | nil => exact .nil
  | cons e es ih =>
    have first := covered e.op (observe b e.touch) (ok e List.mem_cons_self)
    have tail := ih fun y hy => ok y (List.mem_cons_of_mem _ hy)
    simpa only [Station.core,tape,project,canopy,List.map_cons,List.flatMap_cons,List.map_append]
      using first.append tail

end Accelerando.Zen2.Weir
