import Std

namespace Accelerando

/-- Compare sizes without an order-preserving injection. -/
theorem multiplicity {R : Type} [DecidableEq R] (xs ys : List R)
    (bill : ∀ x, xs.count x ≤ ys.count x) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have mem : x ∈ ys := List.count_pos_iff.mp (Nat.lt_of_lt_of_le
      (by rw [List.count_cons_self]; omega) (bill x))
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp mem
    have less : ∀ i, xs.count i ≤ (l ++ r).count i := by
      intro i
      specialize bill i
      by_cases h : x = i
      · subst i; simp at bill ⊢; omega
      simp [h] at bill ⊢
      exact bill
    simpa [← Nat.add_assoc] using ih _ less

end Accelerando
