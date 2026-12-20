import Std

namespace Accelerando.Portfolio

/-- Buy one program before learning which clock will measure it.
    A coordinatewise monotone loss may prefer either endpoint. -/
def Increasing (loss : Nat → Nat → Nat) :=
  ∀ a b u v, a ≤ u → b ≤ v → loss a b ≤ loss u v

variable {space : Nat → Nat → Prop} {a b c d : Nat}

def Ends (space : Nat → Nat → Prop) (a b c d : Nat) :=
  ∀ u v, space u v ↔ (a ≤ u ∧ b ≤ v) ∨ (c ≤ u ∧ d ≤ v)

def Least (space : Nat → Nat → Prop) (loss : Nat → Nat → Nat) (m : Nat) :=
  (∃ u v, space u v ∧ loss u v = m) ∧ ∀ u v, space u v → m ≤ loss u v

theorem choose (h : Ends space a b c d) {loss} (grew : Increasing loss) :
    Least space loss (min (loss a b) (loss c d)) := by
  constructor
  · by_cases first : loss a b ≤ loss c d
    · exact ⟨a,b,(h _ _).mpr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩),(Nat.min_eq_left first).symm⟩
    exact ⟨c,d,(h _ _).mpr (.inr ⟨Nat.le_refl _,Nat.le_refl _⟩),
      (Nat.min_eq_right (by omega)).symm⟩
  intro u v feasible
  rcases (h _ _).mp feasible with ⟨x,y⟩|⟨x,y⟩
  · exact Nat.le_trans (Nat.min_le_left _ _) (grew _ _ _ _ x y)
  exact Nat.le_trans (Nat.min_le_right _ _) (grew _ _ _ _ x y)

def regret (first second : Nat) (a b : Nat) := max (a-first) (b-second)

/-- Worst ratio with common denominator first·second. -/
def ratio (first second : Nat) (a b : Nat) := max (a*second) (b*first)

theorem losses (h : Ends space a b c d) :
    Least space (regret a d) (min (b-d) (c-a)) ∧
    Least space (ratio a d) (min (ratio a d a b) (ratio a d c d)) ∧
    Least space max (min (max a b) (max c d)) := by
  have monotone : Increasing (regret a d) := by
    intro i j u v h₁ h₂
    unfold regret; omega
  refine ⟨?_,choose h ?_,choose h ?_⟩
  · simpa [regret] using choose h monotone
  · intro i j u v x y
    exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.mul_le_mul_right _ x) (Nat.le_max_left _ _),
      Nat.le_trans (Nat.mul_le_mul_right _ y) (Nat.le_max_right _ _)⟩
  intro i j u v x y
  omega

end Accelerando.Portfolio
