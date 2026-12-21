import Accelerando.Validation.Collision

namespace Accelerando.Validation

/-- A prediction can use a different denominator on every observation. -/
structure Quote where
  numerator : Nat
  denominator : Nat
  positive : 0 < denominator

def Quote.near (p q B : Nat) (v : Quote) (t : Nat) :=
  t*q*v.denominator ≤ v.numerator*p + B*v.denominator ∧
  v.numerator*q ≤ (t*p+B)*v.denominator

variable {X : Type}

def Predictable (same : X → X → Prop) (cost : X → Nat) (p q B : Nat) :=
  ∃ guess : X → Quote, (∀ {x y}, same x y → guess x = guess y) ∧
    ∀ x, (guess x).near p q B (cost x)

variable {same : X → X → Prop} {cost : X → Nat} {p q B : Nat}

theorem Predictable.gap (ok : Predictable same cost p q B) {x y : X} (h : same x y) :
    cost x*(q*q) ≤ cost y*(p*p) + B*(p+q) := by
  obtain ⟨g,constant,good⟩ := ok
  have a := Nat.mul_le_mul_right q (good x).1
  have b := Nat.mul_le_mul_right p (good y).2
  rw [constant h,Nat.add_mul,Nat.mul_right_comm _ p q,Nat.mul_right_comm _ (g y).denominator q,
    Nat.mul_right_comm B] at a
  rw [Nat.mul_right_comm _ (g y).denominator p,Nat.add_mul] at b
  apply Nat.le_of_mul_le_mul_right _ (g y).positive
  rw [Nat.mul_add B,← Nat.mul_assoc,← Nat.mul_assoc (cost y),Nat.add_mul,Nat.add_mul]
  rw [Nat.add_mul] at b
  omega

/-- The lower envelope exists even if an observation has an infinite
    fibre, no known size bound, and no computable optimiser. -/
theorem envelope (observable : Equivalence same) (cost : X → Nat) :
    ∃ best : X → X, (∀ x, same x (best x)) ∧
      (∀ x y, same x y → cost (best x) ≤ cost y) ∧
      (∀ x y, same x y → cost (best x) = cost (best y)) := by
  have minimize (x : X) : ∃ z, same x z ∧ ∀ y, same x y → cost z ≤ cost y := by
    suffices ∀ n, ∀ a, same x a → cost a = n → ∃ z, same x z ∧
        ∀ y, same x y → cost z ≤ cost y from this _ x (observable.refl x) rfl
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a ha eq
      by_cases cheap : ∃ y, same x y ∧ cost y < n
      · obtain ⟨y,hy,lt⟩ := cheap
        exact ih _ lt y hy rfl
      exact ⟨a,ha,fun y hy => Nat.le_of_not_gt fun lt => cheap ⟨y,hy,eq ▸ lt⟩⟩
  let best := fun x => Classical.choose (minimize x)
  have fits (x : X) : same x (best x) ∧ ∀ y, same x y → cost (best x) ≤ cost y :=
    Classical.choose_spec (minimize x)
  refine ⟨best,fun x => (fits x).1,fun x => (fits x).2,?_⟩
  intro x y eq
  exact Nat.le_antisymm ((fits x).2 _ (observable.trans eq (fits y).1))
    ((fits y).2 _ (observable.trans (observable.symm eq) (fits x).1))

/-- Even a nonlinear predictor need only know the *minimum* cost
    in its fibre. Price that minimum at the upper edge of tolerance. -/
theorem fibre (observable : Equivalence same) (positive : 0 < q) :
    Predictable same cost p q B ↔
      ∀ x y, same x y → cost x*(q*q) ≤ cost y*(p*p) + B*(p+q) := by
  refine ⟨fun ok _ _ => ok.gap,?_⟩
  intro bound
  obtain ⟨best,hit,least,key⟩ := envelope observable cost
  refine ⟨fun x => ⟨cost (best x)*p+B,q,positive⟩,fun {x y} eq => by dsimp;rw [key x y eq],?_⟩
  intro x
  constructor
  · change cost x*q*q ≤ (cost (best x)*p+B)*p + B*q
    rw [Nat.mul_assoc,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc,← Nat.mul_add]
    exact bound _ _ (hit x)
  exact Nat.mul_le_mul_right q <|
    Nat.add_le_add_right (Nat.mul_le_mul_right p (least _ _ (observable.refl x))) B

end Accelerando.Validation
