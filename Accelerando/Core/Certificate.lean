import Std

namespace Accelerando

variable {Code Trace Cost : Type}

/-- A trace is eligible if it belongs to the stated competitor relaxation.
    Realization must include correctness, safety and termination. -/
structure Certified [LE Cost] (realizes : Code → Trace → Prop)
    (eligible : Trace → Prop) (price : Trace → Cost) (code : Code)
    (lower upper : Cost) : Prop where
  witness : ∃ trace, realizes code trace ∧ eligible trace ∧ price trace = upper
  bound : ∀ trace, eligible trace → lower ≤ price trace

/-- A fixed witness trace meets the lower bound on every eligible trace. -/
abbrev Optimal [LE Cost] (realizes : Code → Trace → Prop)
    (eligible : Trace → Prop) (price : Trace → Cost) (code : Code) (cost : Cost) :=
  Certified realizes eligible price code cost cost

variable {realizes : Code → Trace → Prop} {eligible : Trace → Prop}
    {price next : Trace → Nat} {code : Code} {lo hi : Nat}

theorem Certified.strengthen (proof : Certified realizes eligible price code lo hi)
    (dominates : ∀ t, eligible t → price t ≤ next t)
    (preserves : ∀ t, realizes code t → price t = hi → next t = hi) :
    Certified realizes eligible next code lo hi := by
  obtain ⟨t, run, adm, paid⟩ := proof.witness
  exact ⟨⟨t, run, adm, preserves t run paid⟩,
    fun u h => Nat.le_trans (proof.bound u h) (dominates u h)⟩

theorem Certified.addConstraint (proof : Certified realizes eligible price code lo hi)
    (extra : Trace → Nat) (fits : ∀ t, realizes code t → price t = hi → extra t ≤ hi) :
    Certified realizes eligible (fun t => max (price t) (extra t)) code lo hi :=
  proof.strengthen (fun t _ => Nat.le_max_left _ _) (by
    intro t run cost
    rw [cost, Nat.max_eq_left (fits t run cost)])

end Accelerando
