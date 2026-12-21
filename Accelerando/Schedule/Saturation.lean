import Accelerando.Schedule.Dilate

namespace Accelerando.Joint
open Scoreboard
variable {K R : Type} [DecidableEq K] [DecidableEq R] {p rate : Nat}
  {s : Supply R} {u : R} {z : Tile K R} {ops : List (Instruction K R)}

/-- Both sides of a throughput proof. No start/finish bound is
    implied: a result may still be in flight after many periods. -/
structure Saturated (s : Supply R) (u : R) (rate p : Nat) (z : Tile K R)
    (ops : List (Instruction K R)) : Prop where
  path : Scoreboard.path z = ops
  legal : ∃ file, Run (empty 0) file z
  attained : Repeats s (jobs ops) p [plan z]
  bounded : ∀ t, s u t ≤ rate
  positive : 0 < rate
  tight : demand (fee u) ops = p*rate

namespace Saturated

theorem lift (h : Saturated s u rate p z ops) (g : Dilation R)
    (full : ∀ r : Route R, 0 < meter u ⟨0,r⟩ → g.width r = g.stride)
    {target : Supply R} (enough : ∀ v i, s v (i/g.stride) ≤ target v i)
    (limit : ∀ i, target u i ≤ rate) :
    Saturated target u rate (g.stride*p) (z.map g.beat) (ops.map g.op) := by
  obtain ⟨t,run⟩ := h.legal
  have ok := g.run run
  rw [show g.board (empty (K:=K) 0) = empty 0 by simp [Dilation.board,empty]] at ok
  refine ⟨by rw [g.follows,h.path],⟨_,ok⟩,g.periodic h.path run h.attained enough,
    limit,h.positive,?_⟩
  rw [g.conserved u full,h.tight,Nat.mul_assoc]

/-- Rivals need not use the same job vocabulary or any named
    registers. Charge each admissible plan, not one lowering. -/
theorem excludes (h : Saturated s u rate p z ops)
    {b : List (Job R)} {n : Nat} {ps : Train R} (legal : Repeats s b n ps)
    (cost : ∀ a, Legal s .single b a → demand (fee u) ops ≤ demand (meter u) a) :
    ps.length*p ≤ n := by
  apply Nat.le_of_mul_le_mul_right _ h.positive
  rw [Nat.mul_assoc,← h.tight]
  exact legal.capacity u rate _ h.bounded fun a ok => cost a (legal.copies a ok)

end Saturated
end Accelerando.Joint
