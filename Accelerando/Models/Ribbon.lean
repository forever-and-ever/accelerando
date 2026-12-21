import Accelerando.Schedule.Saturation
import Accelerando.Models.V3.Conveyor

namespace Accelerando.Ribbon
open Joint V3.Conveyor

/-- A timing model for full vectors. One memory instruction retains
    one dispatch, but its issue draw is reserved for d consecutive
    ticks. The register is ready only after the last beat. -/
def memory (r : Route Port) := r.uses.any fun a => a.unit == .read || a.unit == .write

def stretch (d : Nat) (positive : 0 < d) : Dilation Port :=
  ⟨d,positive,fun r => ⟨if memory r then d-1 else 0,by split <;> omega⟩⟩

theorem covers {d : Nat} (positive : 0 < d) (r : Route Port)
    (h : 0 < meter .write ⟨0,r⟩) : (stretch d positive).width r = d := by
  have yes : memory r := by
    obtain ⟨dur,xs⟩ := r
    unfold memory
    simp only [meter,demand] at h
    induction xs with
    | nil => simp at h
    | cons a xs ih =>
      rw [List.map_cons,List.sum_cons] at h
      by_cases ok : a.unit = .write
      · simp [ok]
      rw [if_neg ok,Nat.zero_add] at h
      exact Bool.or_eq_true_iff.mpr (.inr (ih h))
  simp [Dilation.width,stretch,yes,Nat.sub_add_cancel positive]

variable {K : Type} [DecidableEq K]

def code (d : Nat) (positive : 0 < d) (ops : List (Op K)) :=
  (ops.map Op.expand).map (stretch d positive).op

def clock (d : Nat) (positive : 0 < d) (K : Type) [DecidableEq K] :
    Model (List (Op K)) Port :=
  ⟨supply,fun ops => Scoreboard.jobs (code d positive ops)⟩

theorem transfer {p d : Nat} {z : Scoreboard.Tile K Port} {ops : List (Op K)}
    (h : Saturated supply .write 2 p z (ops.map Op.expand)) (positive : 0 < d) :
    Saturated supply .write 2 (d*p) (z.map (stretch d positive).beat) (code d positive ops) :=
  h.lift _ (covers positive) (fun _ _ => Nat.le_refl _) (fun _ => Nat.le_refl _)

end Accelerando.Ribbon
