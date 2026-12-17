import Accelerando.Core.Capacity

namespace Accelerando

variable {Event State : Type}

/-- Lift a local counter invariant and a pressure term to a law on all traces. -/
theorem pressureLaw (step : State → Event → State) (initial : State)
    (count cycles : State → Nat) (charge : Event → Nat) (rate : Nat)
    (adds : ∀ s e, count (step s e) = count s + charge e)
    (covers : ∀ s, count s ≤ rate * cycles s) :
    Capacity charge (fun trace => cycles (trace.foldl step initial)) rate := by
  intro trace
  have h := covers (trace.foldl step initial)
  rw [demand_fold step count charge adds] at h
  exact Nat.le_trans (Nat.le_add_left _ _) h

end Accelerando
