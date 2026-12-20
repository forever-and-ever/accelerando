import Std

namespace Accelerando.Mass
noncomputable section
open Classical

variable {n : Nat}
abbrev Weight (n : Nat) := Fin n → Nat
abbrev Area (n : Nat) := Fin n → Prop

def total (w : Weight n) := ((List.finRange n).map w).sum

def bill (w : Weight n) (u : Area n) :=
  total (fun i => if u i then w i else 0)

def excess (w : Weight n) (l : Nat) := fun i => w i - l

theorem const (a : Nat) : total (fun _ : Fin n => a) = n*a := by
  simp [total,List.map_const']

theorem add (a b : Weight n) :
    total (fun i => a i+b i) = total a + total b := by
  unfold total
  generalize List.finRange n = xs
  induction xs with
  | nil => rfl
  | cons i is ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem mono {a b : Weight n} (h : ∀ i, a i ≤ b i) : total a ≤ total b := by
  unfold total
  generalize List.finRange n = xs
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i is ih => exact Nat.add_le_add (h i) ih

theorem scale (c : Nat) (w : Weight n) :
    total (fun i => c*w i) = c*total w := by
  unfold total
  generalize List.finRange n = xs
  induction xs with
  | nil => simp
  | cons i is ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

variable {u v : Area n} {w : Weight n} {l : Nat}

theorem larger (w : Weight n) (h : ∀ i, u i → v i) : bill w u ≤ bill w v := by
  apply mono
  intro i
  by_cases m : u i
  · simp [m,h i m]
  simp [m]

theorem union (w : Weight n) (u v : Area n) :
    bill w (fun i => u i ∨ v i) ≤ bill w u + bill w v := by
  unfold bill
  rw [← add]
  apply mono
  intro i
  by_cases a : u i <;> by_cases b : v i <;> simp [a,b]

theorem zero (h : ∀ i, u i → w i ≤ l) : bill (excess w l) u = 0 := by
  have all : (fun i => if u i then excess w l i else 0) = (fun _ => 0) := by
    funext i
    split
    · next m => exact Nat.sub_eq_zero_of_le (h _ m)
    rfl
  rw [bill,all,const,Nat.mul_zero]

theorem single (w : Weight n) (i : Fin n) : bill w (· = i) = w i := by
  have sum (xs : List (Fin n)) (ok : xs.Nodup) :
      (xs.map fun j => if j = i then w j else 0).sum = if i ∈ xs then w i else 0 := by
    induction xs with
    | nil => simp
    | cons j js ih =>
      obtain ⟨ne,rest⟩ := List.nodup_cons.mp ok
      by_cases eq : j = i
      · subst j; simp [ih rest,ne]
      simp [ih rest,eq,Ne.symm eq]
  let f : Weight n := fun j => if j = i then w j else 0
  suffices bill w (· = i) = total f by
    rw [this]
    simpa only [List.mem_finRange,if_true,total,f] using sum _ (List.nodup_finRange n)
  apply congrArg total
  funext j
  by_cases h : j = i <;> simp [f,h]

theorem list (w : Weight n) (xs : List (Fin n)) :
    bill w (· ∈ xs) ≤ (xs.map w).sum := by
  induction xs with
  | nil =>
    have empty : bill w (· ∈ ([] : List (Fin n))) = total (fun _ : Fin n => 0) := by
      apply congrArg total
      funext i
      simp
    rw [empty,const,Nat.mul_zero]; exact Nat.le_refl _
  | cons i is ih =>
    simp only [List.mem_cons,List.map_cons,List.sum_cons]
    exact Nat.le_trans (union w _ _) (Nat.add_le_add (Nat.le_of_eq (single _ _)) ih)

theorem list_bound (xs : List (Fin n)) {cap : Nat}
    (incl : ∀ i, u i → i ∈ xs) (bound : ∀ i, u i → w i ≤ cap) :
    bill w u ≤ xs.length * cap := by
  have first : bill w u ≤ bill (fun _ => cap) u := by
    apply mono
    intro i
    split
    · next h => exact bound i h
    exact Nat.le_refl _
  apply Nat.le_trans first
  apply Nat.le_trans (larger _ incl)
  simpa only [List.map_const',List.sum_replicate_nat] using list (fun _ => cap) xs

def missing (xs : List (Fin n)) : Weight n := fun i => if i ∈ xs then 0 else 1

theorem missing_bound (xs : List (Fin n)) :
    n - xs.length ≤ total (missing xs) := by
  have count := list (fun _ => 1) xs
  simp only [List.map_const',List.sum_replicate_nat,Nat.mul_one] at count
  have partition : total (missing xs) + bill (fun _ => 1) (· ∈ xs) = n := by
    unfold bill
    rw [← add]
    have unity : (fun i => missing xs i + @ite Nat (i ∈ xs) (propDecidable _) 1 0) =
        (fun _ => 1) := by
      funext i
      by_cases h : i ∈ xs <;> simp [missing,h]
    rw [unity,const,Nat.mul_one]
  omega

theorem clip {budget : Nat} (le : l ≤ budget) (pay : bill w u ≤ budget) :
    l + bill (excess w l) u ≤ budget := by
  by_cases small : ∀ i, u i → w i ≤ l
  · rw [zero small,Nat.add_zero]; exact le
  obtain ⟨i,bad⟩ := not_forall.mp small
  have hi := not_imp.mp bad
  have one : bill (fun _ => l) (· = i) = l := single _ i
  suffices bill (fun _ => l) (· = i) + bill (excess w l) u ≤ bill w u by
    rw [one] at this; exact Nat.le_trans this pay
  unfold bill
  rw [← add]
  apply mono
  intro j
  by_cases same : j = i
  · subst j
    simp only [hi.1,if_true,excess]
    omega
  simp only [same,if_false,Nat.zero_add,excess]
  split <;> omega

theorem covers (h : ∀ i, u i ∨ w i ≤ l) :
    total w ≤ n*l + bill (excess w l) u := by
  rw [← const, bill, ← add]
  apply mono
  intro i
  specialize h i
  unfold excess
  rcases h with inU | small
  · rw [if_pos inU]; omega
  omega

end
end Accelerando.Mass
