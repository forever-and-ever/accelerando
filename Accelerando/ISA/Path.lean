import Accelerando.ISA.Symbol

namespace Accelerando.ISA

/-- PC offsets are relative to the start of a symbol. A block may
    emit any number of events. A missing step is not a return. -/
abbrev Step (S E : Type) := Nat → S → Option (Nat × S × List E)

inductive Path {S E : Type} (step : Step S E) (stop : Nat) :
    Nat → S → S → List E → Prop where
  | done (s) : Path step stop stop s s []
  | next {pc s pc' s' events t tr} :
      pc ≠ stop → step pc s = some (pc',s',events) → Path step stop pc' s' t tr →
      Path step stop pc s t (events ++ tr)

variable {S E : Type} {step : Step S E} {pc stop : Nat} {s t u : S} {tr other : List E}

theorem Path.unique (h : Path step stop pc s t tr) (g : Path step stop pc s u other) :
    tr = other ∧ t = u := by
  induction h generalizing u other with
  | done =>
    cases g with
    | done => exact ⟨rfl,rfl⟩
    | next ne => contradiction
  | next ne read _ ih =>
    cases g with
    | done => contradiction
    | next _ second more =>
      rw [read] at second
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Option.some.inj second)
      obtain ⟨rfl,rfl⟩ := ih more
      exact ⟨rfl,rfl⟩

end Accelerando.ISA
