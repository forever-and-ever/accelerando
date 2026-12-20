import Accelerando.Schedule.Interrupt
import Accelerando.Models.V3.Conveyor

namespace Accelerando.V3.Conveyor
open Joint

/-- Every port reservation, including each half of a normalized
    instruction, falls at the start of its job. -/
theorem immediate {K : Type} [DecidableEq K] (ops : List (Op K)) :
    Cadence.Instant ((clock K).lower ops) := by
  let f := fun op : Op K =>
    (∀ v ∈ op.expand.front.uses, v.tick = 0) ∧
    (∀ v ∈ op.expand.execute.uses, v.tick = 0)
  have zero : ∀ op, f op := by
    rintro ⟨form,s,t⟩
    simp only [f,Op.expand]
    cases form <;> decide +kernel
  suffices ∀ (m : Scoreboard.File K (Option Nat)) i (xs : List (Op K)),
      Cadence.Instant (Scoreboard.lower m i (xs.map Op.expand)) from this _ _ _
  intro m i xs
  induction xs generalizing m i with
  | nil => simp [Cadence.Instant,Scoreboard.lower]
  | cons op xs ih =>
    intro j mem r allowed
    rw [List.map_cons,Scoreboard.lower,Scoreboard.gates,List.mem_append,List.mem_cons,
      List.mem_singleton] at mem
    rcases mem with (rfl|rfl)|more
    · rw [List.mem_singleton] at allowed
      rw [allowed];exact (zero op).1
    · rw [List.mem_singleton] at allowed
      rw [allowed];exact (zero op).2
    exact ih _ _ j more r allowed

end Accelerando.V3.Conveyor
