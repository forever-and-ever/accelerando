import Std

namespace Accelerando.ISA

/-- Iterate a nonempty, single-back-edge region. The exit decision uses
    the state after the whole body, including its flag-setting operation. -/
inductive Loop {S : Type} (safe : S → Prop) (step : S → S) (done : S → Bool) :
    S → Nat → S → Prop where
  | exit {s} : safe s → done (step s) = true → Loop safe step done s 1 (step s)
  | taken {s n t} : safe s → done (step s) = false → Loop safe step done (step s) n t →
      Loop safe step done s (n+1) t

variable {S : Type} {safe : S → Prop} {step : S → S} {done : S → Bool}

theorem Loop.unique {s t u : S} {n m : Nat} (a : Loop safe step done s n t)
    (b : Loop safe step done s m u) : n = m ∧ t = u := by
  induction a generalizing u m with
  | exit _ eq =>
    cases b with
    | exit => exact ⟨rfl, rfl⟩
    | taken _ nz => simp [eq] at nz
  | taken _ nz _ ih =>
    cases b with
    | exit _ eq => simp [eq] at nz
    | taken _ _ later =>
      obtain ⟨rfl, rfl⟩ := ih later
      exact ⟨rfl, rfl⟩

/-- The invariant is indexed by the number of iterations still owed. -/
theorem Loop.countdown (inv : Nat → S → Prop)
    (progress : ∀ k s, inv (k+1) s →
      safe s ∧ inv k (step s) ∧ (done (step s) = true ↔ k = 0))
    {k : Nat} {s : S} (pos : 0 < k) (start : inv k s) :
    ∃ t, Loop safe step done s k t ∧ inv 0 t := by
  induction k generalizing s with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨valid, next, stop⟩ := progress k s start
    cases k with
    | zero => exact ⟨_, .exit valid (stop.mpr rfl), next⟩
    | succ k =>
      obtain ⟨t, tail, post⟩ := ih (by omega) next
      exact ⟨t, .taken valid (by simpa using stop) tail, post⟩

/-- Lift a counted execution to a second machine, preserving safety
    and the decision at every back edge, including the last one. -/
theorem Loop.simulate {T : Type} {permitted : T → Prop} {next : T → T}
    {stop : T → Bool} (pair : S → T → Prop)
    (tick : ∀ a b, safe a → pair a b →
      permitted b ∧ pair (step a) (next b) ∧ done (step a) = stop (next b))
    {s t : S} {n : Nat} (ran : Loop safe step done s n t)
    {x : T} (start : pair s x) : ∃ y, Loop permitted next stop x n y ∧ pair t y := by
  induction ran generalizing x with
  | exit ok last =>
    obtain ⟨legal,h,eq⟩ := tick _ _ ok start
    exact ⟨_,.exit legal (eq.symm.trans last),h⟩
  | taken ok more _ ih =>
    obtain ⟨legal,h,eq⟩ := tick _ _ ok start
    obtain ⟨y,tail,final⟩ := ih h
    exact ⟨y,.taken legal (eq.symm.trans more) tail,final⟩

end Accelerando.ISA
