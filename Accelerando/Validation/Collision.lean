import Std

namespace Accelerando.Validation

/-- Both actual and predicted work are in common units. The error budget
    is p/q, expressed without floating point or logarithms. -/
def Fits (p q prediction actual : Nat) : Prop :=
  q * actual ≤ p * prediction ∧ q * prediction ≤ p * actual

/-- A shared feature value rules out *every* estimator on that feature
    space, not merely one choice of parameters. -/
theorem collision {Sample Feature : Type} {p q : Nat}
    {key : Sample → Feature} {measured : Sample → Nat} {a b : Sample}
    (same : key a = key b)
    (gap : p * p * measured a < q * q * measured b) (predict : Feature → Nat) :
    ¬ (Fits p q (predict (key a)) (measured a) ∧ Fits p q (predict (key b)) (measured b)) := by
  rw [same]
  rintro ⟨⟨_, left⟩, ⟨right, _⟩⟩
  have first := Nat.mul_le_mul_left q right
  have last := Nat.mul_le_mul_left p left
  rw [← Nat.mul_assoc q p, Nat.mul_comm q p, Nat.mul_assoc] at first
  rw [Nat.mul_assoc p, Nat.mul_assoc q] at gap
  exact Nat.not_lt_of_ge (Nat.le_trans first last) gap

/-- No shared rational estimate, regardless of its denominator. -/
theorem incompatible {p q lo hi : Nat} (gap : p * p * lo < q * q * hi)
    {d : Nat} (positive : 0 < d) (n : Nat) :
    ¬ (Fits p q n (d * lo) ∧ Fits p q n (d * hi)) := by
  have scaled := Nat.mul_lt_mul_of_pos_left gap positive
  rw [Nat.mul_left_comm d (p*p), Nat.mul_left_comm d (q*q)] at scaled
  exact collision (key := fun _ : Nat => ()) (measured := fun x => d * x)
    (a := lo) (b := hi) rfl scaled (fun _ => n)

variable {Sample Feature : Type} [DecidableEq Feature]

/-- Maximum observation in one feature class, zero if absent. -/
def peak (key : Sample → Feature) (measure : Sample → Nat) (k : Feature) :
    List Sample → Nat
  | [] => 0
  | x::xs => if key x = k then max (measure x) (peak key measure k xs)
             else peak key measure k xs

private theorem member_le_peak (key : Sample → Feature) (measure : Sample → Nat)
    {xs : List Sample} {x : Sample} (mem : x ∈ xs) :
    measure x ≤ peak key measure (key x) xs := by
  induction xs with
  | nil => contradiction
  | cons h t ih =>
    rw [peak]
    rcases List.mem_cons.mp mem with rfl | later
    · rw [if_pos rfl]; exact Nat.le_max_left _ _
    · split
      · exact Nat.le_trans (ih later) (Nat.le_max_right _ _)
      · exact ih later

private theorem peak_le {key : Sample → Feature} {measure : Sample → Nat}
    {k : Feature} {xs : List Sample} {scale bound : Nat}
    (ok : ∀ x ∈ xs, key x = k → scale * measure x ≤ bound) :
    scale * peak key measure k xs ≤ bound := by
  induction xs with
  | nil => simp [peak]
  | cons h t ih =>
    have tail := ih (fun x mem => ok x (List.mem_cons_of_mem _ mem))
    rw [peak]
    split
    next eq =>
      by_cases le : measure h ≤ peak key measure k t
      · rw [Nat.max_eq_right le]; exact tail
      · rw [Nat.max_eq_left (Nat.le_of_not_ge le)]; exact ok h (by simp) eq
    next => exact tail

/-- Exact feasibility on finite observations. If all colliding pairs pass,
    q/p times each class maximum supplies a common rational predictor. -/
theorem feasible_iff (xs : List Sample) (key : Sample → Feature)
    (measure : Sample → Nat) {p q : Nat} (positive : 0 < p) :
    (∃ d > 0, ∃ predict : Feature → Nat, ∀ x ∈ xs,
      Fits p q (predict (key x)) (d * measure x)) ↔
    ∀ a ∈ xs, ∀ b ∈ xs, key a = key b → q * q * measure b ≤ p * p * measure a := by
  constructor
  · rintro ⟨d, hd, predict, ok⟩ a ha b hb same
    apply Nat.le_of_not_gt
    intro gap
    exact incompatible gap hd _ ⟨ok a ha, same.symm ▸ ok b hb⟩
  · intro pairs
    refine ⟨p, positive, fun k => q * peak key measure k xs, ?_⟩
    intro x mem
    constructor
    · rw [Nat.mul_left_comm q p]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (member_le_peak key measure mem))
    · rw [← Nat.mul_assoc q, ← Nat.mul_assoc p]
      exact peak_le fun y hy eq => pairs x mem y hy eq.symm

end Accelerando.Validation
