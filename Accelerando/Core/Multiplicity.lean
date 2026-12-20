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

theorem copies {K V : Type} [DecidableEq K] [DecidableEq V] (ys : List K) (f : K → V) (k : K) :
    ys.count k ≤ (ys.map f).count (f k) := by
  induction ys with
  | nil => simp
  | cons j js ih =>
    by_cases h : j = k
    · subst j; simp only [List.map_cons,List.count_cons_self]; omega
    rw [List.count_cons_of_ne h,List.map_cons]
    exact Nat.le_trans ih List.count_le_count_cons

end Accelerando
