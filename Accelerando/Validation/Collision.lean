import Accelerando.Bounds.Order

namespace Accelerando.Validation

/-- Both actual and predicted work are in common units. The error budget
    is p/q, expressed without floating point or logarithms. -/
def Fits (p q prediction actual : Nat) : Prop :=
  q * actual ≤ p * prediction ∧ q * prediction ≤ p * actual

/-- An underestimate on the slow sample cannot be repaired by lowering
    it further. Even arbitrary rational predictions in the wrong order
    miss at least one observation once the ratio exceeds (p/q)². -/
theorem reversal {p q lo hi small large d : Nat} (gap : p*p*lo < q*q*hi)
    (positive : 0 < d) (order : small ≤ large) :
    ¬ (Fits p q large (d*lo) ∧ Fits p q small (d*hi)) := by
  rintro ⟨⟨_,left⟩,⟨right,_⟩⟩
  have first := Nat.mul_le_mul_left q (Nat.le_trans right (Nat.mul_le_mul_left p order))
  have last := Nat.mul_le_mul_left p left
  rw [← Nat.mul_assoc q p, Nat.mul_comm q p, Nat.mul_assoc] at first
  have scaled := Nat.mul_lt_mul_of_pos_left gap positive
  rw [Nat.mul_left_comm d (p*p), Nat.mul_left_comm d (q*q),
    Nat.mul_assoc p, Nat.mul_assoc q] at scaled
  exact Nat.not_lt_of_ge (Nat.le_trans first last) scaled

/-- No shared rational estimate, regardless of its denominator. -/
theorem incompatible {p q lo hi : Nat} (gap : p * p * lo < q * q * hi)
    {d : Nat} (positive : 0 < d) (n : Nat) :
    ¬ (Fits p q n (d * lo) ∧ Fits p q n (d * hi)) := by
  exact reversal gap positive (Nat.le_refl n)

/-- A shared feature value rules out *every* estimator on that feature
    space, not merely one choice of parameters. -/
theorem collision {Sample Feature : Type} {p q : Nat}
    {key : Sample → Feature} {measured : Sample → Nat} {a b : Sample}
    (same : key a = key b)
    (gap : p * p * measured a < q * q * measured b) (predict : Feature → Nat) :
    ¬ (Fits p q (predict (key a)) (measured a) ∧ Fits p q (predict (key b)) (measured b)) := by
  rw [same]
  simpa only [Nat.one_mul] using incompatible gap (by decide : 0 < 1) (predict (key b))

variable {Sample Feature : Type}

section Order
variable (le : Feature → Feature → Prop) [DecidableRel le]

/-- Largest measurement among the features required to cost no more
    than k. Values at unobserved features are included in the fit. -/
def downset (key : Sample → Feature) (measure : Sample → Nat) (k : Feature) :
    List Sample → Nat
  | [] => 0
  | x::xs => if le (key x) k then max (measure x) (downset key measure k xs)
             else downset key measure k xs

theorem downset_le {k : Feature} {xs : List Sample} {key : Sample → Feature}
    {measure : Sample → Nat} {scale bound : Nat} :
    scale * downset le key measure k xs ≤ bound ↔
      ∀ x ∈ xs, le (key x) k → scale * measure x ≤ bound := by
  induction xs with
  | nil => simp [downset]
  | cons a as ih =>
    by_cases h : le (key a) k
    · rw [downset, if_pos h, ← Nat.mul_max_mul_left, Nat.max_le, ih]
      simp [h]
    · simp [downset, h, ih]

theorem covered (key : Sample → Feature) (measure : Sample → Nat)
    {xs : List Sample} {x : Sample} {k : Feature} (mem : x ∈ xs) (ok : le (key x) k) :
    measure x ≤ downset le key measure k xs := by
  have h := (downset_le le (scale := 1) (xs := xs) (measure := measure)
    (key := key) (k := k)).mp (Nat.le_refl _) x mem ok
  simpa using h

theorem downset_mono [Trans le le le] (key : Sample → Feature) (measure : Sample → Nat)
    (xs : List Sample) : Respects le (fun k => downset le key measure k xs) := by
  intro a b h
  have step : 1 * downset le key measure a xs ≤ downset le key measure b xs := by
    apply (downset_le le).mpr
    intro x hx xa
    rw [Nat.one_mul]
    exact covered le key measure hx (Trans.trans xa h)
  simpa using step

/-- Exact finite test for a monotone clock on any decidable preorder.
    The smallest compatible predictor is q/p times the downward envelope. -/
theorem monotone_iff [Std.Refl le] [Trans le le le]
    (xs : List Sample) (key : Sample → Feature)
    (measure : Sample → Nat) {p q : Nat} (positive : 0 < p) :
    (∃ d > 0, ∃ predict : Feature → Nat,
      Respects le predict ∧
      ∀ x ∈ xs, Fits p q (predict (key x)) (d * measure x)) ↔
    ∀ a ∈ xs, ∀ b ∈ xs, le (key b) (key a) → q*q*measure b ≤ p*p*measure a := by
  constructor
  · rintro ⟨d,hd,predict,mono,ok⟩ a ha b hb h
    apply Nat.le_of_not_gt
    exact fun gap => reversal gap hd (mono h) ⟨ok a ha,ok b hb⟩
  · intro pairs
    refine ⟨p,positive,fun k => q * downset le key measure k xs,?_,?_⟩
    · exact fun _ _ h => Nat.mul_le_mul_left _ (downset_mono le key measure xs h)
    intro x mem
    constructor
    · rw [Nat.mul_left_comm q p]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (covered le key measure mem (Std.Refl.refl _)))
    · rw [← Nat.mul_assoc q, ← Nat.mul_assoc p]
      exact (downset_le le).mpr fun y hy h => pairs x mem y hy h

end Order

variable [DecidableEq Feature]

abbrev peak (key : Sample → Feature) (measure : Sample → Nat) := downset Eq key measure

/-- Exact feasibility on finite observations. If all colliding pairs pass,
    q/p times each class maximum supplies a common rational predictor. -/
theorem feasible_iff (xs : List Sample) (key : Sample → Feature)
    (measure : Sample → Nat) {p q : Nat} (positive : 0 < p) :
    (∃ d > 0, ∃ predict : Feature → Nat, ∀ x ∈ xs,
      Fits p q (predict (key x)) (d * measure x)) ↔
    ∀ a ∈ xs, ∀ b ∈ xs, key a = key b → q * q * measure b ≤ p * p * measure a := by
  letI : Std.Refl (@Eq Feature) := ⟨fun _ => rfl⟩
  have ordered := monotone_iff Eq xs key measure (q := q) positive
  constructor
  · rintro ⟨d,hd,predict,ok⟩ a ha b hb same
    exact ordered.mp ⟨d,hd,predict,fun _ _ h => Nat.le_of_eq (congrArg predict h),ok⟩ a ha b hb same.symm
  · intro pairs
    obtain ⟨d,hd,predict,_,ok⟩ := ordered.mpr fun a ha b hb h => pairs a ha b hb h.symm
    exact ⟨d,hd,predict,ok⟩

end Accelerando.Validation
