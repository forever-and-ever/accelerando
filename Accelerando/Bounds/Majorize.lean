import Accelerando.Bounds.Bands

namespace Accelerando.Bands
variable {X : Type}

theorem cap (n : X → Nat) (xs : List X) (H : Nat) :
    area n xs H ≤ min (demand n xs) (xs.length*H) := by
  induction xs with
  | nil => simp [area,demand]
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul]
    change min H (n x) + area n xs H ≤ min (n x + demand n xs) _
    omega

/-- Even if all residual mass belongs to a single row, it will
    occupy every remaining layer up to exhaustion. -/
theorem floor (n : X → Nat) (xs : List X) {K H : Nat} (le : K ≤ H) :
    min (demand n xs) (area n xs K + (H-K)) ≤ area n xs H := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    change min (n x + demand n xs) (min K (n x) + area n xs K + (H-K)) ≤
      min H (n x) + area n xs H
    have := cap n xs K
    omega

private theorem spread (H m R : Nat) (ok : R ≤ m*H) :
    ∃ xs : List Nat, xs.length = m ∧ demand id xs = R ∧ area id xs H = R := by
  induction m generalizing R with
  | zero =>
    rw [Nat.zero_mul] at ok
    exact ⟨[],rfl,(Nat.eq_zero_of_le_zero ok).symm,(Nat.eq_zero_of_le_zero ok).symm⟩
  | succ m ih =>
    rw [Nat.succ_mul] at ok
    obtain ⟨xs,len,c,d⟩ := ih (R-H) (by omega)
    refine ⟨min R H::xs,by simp [len],?_,?_⟩
    · change min R H + demand id xs = R
      omega
    change min H (min R H) + area id xs H = R
    omega

theorem attained (m R H A : Nat) (pos : 0 < m) :
    (∃ xs : List Nat, xs.length = m ∧ demand id xs = R ∧ area id xs H = A) ↔
      min R H ≤ A ∧ A ≤ min R (m*H) := by
  constructor
  · rintro ⟨xs,rfl,rfl,rfl⟩
    refine ⟨?_,cap ..⟩
    simpa [area,demand,List.map_const'] using floor id xs (Nat.zero_le H)
  rintro ⟨lo,hi⟩
  by_cases flat : A = R
  · subst A
    exact spread H m R (by omega)
  cases m with
  | zero => contradiction
  | succ m =>
    rw [Nat.succ_mul] at hi
    obtain ⟨xs,len,c,d⟩ := spread H m (A-H) (by omega)
    refine ⟨(H+(R-A))::xs,by simp [len],?_,?_⟩
    · change H+(R-A) + demand id xs = R
      omega
    change min H (H+(R-A)) + area id xs H = A
    omega

theorem lift (K h : Nat) (xs : List Nat) :
    area id (xs.map (K+·)) (K+h) = xs.length*K + area id xs h ∧
    demand id (xs.map (K+·)) = xs.length*K + demand id xs := by
  induction xs with
  | nil => simp [area,demand]
  | cons x xs ih =>
    rw [List.map_cons,List.length_cons,Nat.succ_mul]
    change min (K+h) (K+x) + area id (xs.map (K+·)) (K+h) = _ ∧
      K+x + demand id (xs.map (K+·)) = _
    change min (K+h) (K+x) + _ = _ + (min h x + area id xs h) ∧
      _ = _ + (x + demand id xs)
    omega

end Accelerando.Bands
