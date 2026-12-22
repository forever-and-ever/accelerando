import Accelerando.Schedule.Shadow
import Accelerando.Results.Crucible.Limit

namespace Accelerando.Crucible
open V3.Conveyor Joint
open Widen (canonical)
open AArch64.Extend (Insn)

variable {K : Type} (p : Tariff)

def prices : Shadow Port := [(.read,p.mint),(.write,p.transfer)]

def cool (t : Stamped K) := t.extra = 0 ∧ t.op.form ≠ .vector ∧ t.single = 0

instance (t : Stamped K) : Decidable (cool t) := by unfold cool;infer_instance

theorem issued (t : Stamped K) (h : cool t) :
    [0,point p t] = Shadow.menu (prices p) t.op.expand := by
  obtain ⟨⟨f,x,y⟩,e,k⟩ := t
  obtain ⟨rfl,skip,zero⟩ := h
  rw [point,zero,Nat.zero_mul,Nat.add_zero]
  cases f <;> first | exact (skip rfl).elim | rfl | simp [Stamped.mints,Stamped.writes,Op.writes,
    Op.expand,Shadow.menu,prices,Shadow.price,Shadow.quote,front,issue,route,demand,load]

theorem charge {ops : List (Stamped K)} (ok : ∀ t ∈ ops, cool t) :
    fees p ops = ((ops.map Stamped.op).map Op.expand).flatMap (Shadow.menu (prices p)) := by
  induction ops with
  | nil => rfl
  | cons t ts ih =>
    rw [List.forall_mem_cons] at ok
    simp only [List.map_cons,List.flatMap_cons,← ih ok.2,← issued p t ok.1]
    rfl

def clean (xs : List Insn) := ∀ t ∈ enrich xs, cool t

instance (xs : List Insn) : Decidable (clean xs) := by unfold clean;infer_instance

private theorem link {a b} (x : clean a) (y : clean b) : clean (a++b) := by
  unfold clean enrich
  rw [List.flatMap_append,List.forall_mem_append]
  exact ⟨x,y⟩

theorem minimal (g t : Nat) : ∀ n ∈ through g t, cool n := by
  have base (g : Nat) : clean (strip canonical g) := by
    induction g with
    | zero => exact fun _ h => nomatch h
    | succ i ih =>
      apply link ih
      change clean (run canonical 0)
      decide +kernel
  have repeats : clean (List.replicate t (lap canonical g)).flatten := by
    induction t with
    | zero => exact fun _ h => nomatch h
    | succ t ih =>
      rw [List.replicate_succ,List.flatten_cons]
      apply link _ ih
      apply link (link (base g) _)
      · change clean [subtract canonical 0,back 0]; decide +kernel
      change clean [advance 0];decide +kernel
  apply link (link _ repeats)
  · decide +kernel
  change clean (setup canonical 0)
  decide +kernel

theorem menu {g t : Nat} {z : Scoreboard.Tile AArch64.Stencil.Reg Port}
    (path : Scoreboard.path z = ((through g t).map Stamped.op).map Op.expand) :
    fees p (through g t) = Shadow.rates (prices p) (Scoreboard.plan z) := by
  rw [charge p (minimal g t),← path,Shadow.attach]

end Accelerando.Crucible
