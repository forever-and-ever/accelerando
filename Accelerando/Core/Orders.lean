import Std

namespace Accelerando.Orders

def count : Nat → Nat
  | 0 => 1
  | n+1 => count n * (n+1)

/-- Mixed-radix indexing without enumerating the preceding orders. -/
def unpack : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,k => (unpack n (k/(n+1))).insertIdx (k%(n+1)) n

theorem perm (n k : Nat) : (unpack n k).Perm (List.range n) := by
  induction n generalizing k with
  | zero => simp [unpack]
  | succ n ih =>
    have smaller := ih (k/(n+1))
    have size := smaller.length_eq
    rw [List.length_range] at size
    rw [unpack,List.range_succ]
    have atPos : k%(n+1) ≤ (unpack n (k/(n+1))).length := by
      rw [size]
      exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
    apply (List.perm_insertIdx n _ atPos).trans
    apply (smaller.cons n).trans
    simpa using (List.perm_middle (a := n) (l₁ := List.range n) (l₂ := [])).symm

private theorem cut {l r : List Nat} {x i j : Nat} (a : i ≤ l.length) (b : j ≤ r.length)
    (left : x ∉ l) (right : x ∉ r)
    (eq : l.insertIdx i x = r.insertIdx j x) : i = j ∧ l = r := by
  induction l generalizing r i j with
  | nil =>
    obtain rfl := Nat.eq_zero_of_le_zero a
    cases j with
    | zero => simpa using eq
    | succ j =>
      cases r with
      | nil => contradiction
      | cons y ys =>
        have same := (List.cons.inj eq).1
        exact False.elim (right (List.mem_cons.mpr (.inl same)))
  | cons y ys ih =>
    cases i with
    | zero =>
      cases j with
      | zero => simpa using eq
      | succ j =>
        cases r with
        | nil => contradiction
        | cons z zs => exact False.elim (right (List.mem_cons.mpr (.inl (List.cons.inj eq).1)))
    | succ i =>
      cases j with
      | zero => exact False.elim (left (List.mem_cons.mpr (.inl (List.cons.inj eq).1.symm)))
      | succ j =>
        cases r with
        | nil => contradiction
        | cons z zs =>
          obtain ⟨rfl,rest⟩ := List.cons.inj eq
          obtain ⟨rfl,rfl⟩ := ih (Nat.le_of_succ_le_succ a) (Nat.le_of_succ_le_succ b)
            (fun h => left (List.mem_cons_of_mem _ h)) (fun h => right (List.mem_cons_of_mem _ h)) rest
          exact ⟨rfl,rfl⟩

theorem distinct {n i j : Nat} (a : i < count n) (b : j < count n)
    (eq : unpack n i = unpack n j) : i = j := by
  induction n generalizing i j with
  | zero => simp [count] at a b; omega
  | succ n ih =>
    have room (x : Nat) : x%(n+1) ≤ (unpack n (x/(n+1))).length := by
      rw [(perm _ _).length_eq,List.length_range]
      exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
    have absent (x : Nat) : n ∉ unpack n x := by rw [(perm _ _).mem_iff]; simp
    rw [unpack,unpack] at eq
    obtain ⟨m,r⟩ := cut (room i) (room j) (absent _) (absent _) eq
    rw [count] at a b
    have high := ih ((Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr a)
      ((Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr b) r
    have id := Nat.mod_add_div i (n+1)
    rw [m,high,Nat.mod_add_div] at id
    exact id.symm

end Accelerando.Orders
