import Accelerando.Schedule.Loom

namespace Accelerando.Joint.Radix

variable {I R : Type}

def pack (b : Nat) (atCell amount : I → Nat) (xs : List I) :=
  demand (fun x => b ^ atCell x * amount x) xs

def count (atCell amount : I → Nat) (xs : List I) (k : Nat) :=
  demand (fun x => if atCell x = k then amount x else 0) xs

/-- Isolate any coefficient without assuming sorted inputs, a dense
    index set, unit reservations or a collision-free encoding. -/
theorem digit {b : Nat} (cell amount : I → Nat) (xs : List I)
    (safe : demand amount xs < b) (k : Nat) :
    pack b cell amount xs / b^k % b = count cell amount xs k := by
  have pos : 0 < b := by omega
  have scale : 0 < b^k := Nat.pow_pos pos
  let below := fun x => if cell x < k then b^cell x * amount x else 0
  let above := fun x => if k < cell x then b^(cell x-(k+1)) * amount x else 0
  have eq : pack b cell amount xs = demand below xs +
      b^k * (count cell amount xs k + b * demand above xs) := by
    clear safe
    induction xs with
    | nil => simp [pack,count,demand]
    | cons x rest ih =>
      have part : b^cell x * amount x = below x +
          b^k * ((if cell x = k then amount x else 0) + b * above x) := by
        rcases Nat.lt_trichotomy (cell x) k with lt|same|gt
        · simp [below,above,lt,Nat.ne_of_lt lt,Nat.not_lt.mpr (Nat.le_of_lt lt)]
        · simp [below,above,same]
        simp [below,above,gt,Nat.ne_of_gt gt,Nat.not_lt.mpr (Nat.le_of_lt gt)]
        conv => lhs; rw [show cell x = k+1+(cell x-(k+1)) by omega,Nat.pow_add,Nat.pow_succ]
        simp only [Nat.mul_assoc]
      simp only [pack,count,demand,List.map_cons,List.sum_cons,Nat.mul_add] at ih part ⊢
      omega
  have small : demand below xs < b^k := by
    cases k with
    | zero =>
      have nil : demand below xs = 0 := by
        clear eq safe
        induction xs with
        | nil => rfl
        | cons x xs ih => change below x + demand below xs = 0; rw [ih]; simp [below]
      rw [nil]; exact scale
    | succ t =>
      have le : demand below xs ≤ b^t * demand amount xs := by
        clear safe eq
        induction xs with
        | nil => simp [demand]
        | cons x rest ih =>
          change below x + _ ≤ b^t * (amount x + _)
          rw [Nat.mul_add]
          refine Nat.add_le_add ?_ ih
          unfold below
          split
          · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos (by omega))
          exact Nat.zero_le _
      rw [Nat.pow_succ]
      exact Nat.lt_of_le_of_lt le (Nat.mul_lt_mul_of_pos_left safe (Nat.pow_pos pos))
  have fit : count cell amount xs k < b := by
    refine Nat.lt_of_le_of_lt (demand_mono ?_) safe
    intro x _
    split <;> omega
  rw [eq,Nat.add_mul_div_left _ _ scale,Nat.div_eq_of_lt small,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt fit]

def test (cap : Supply R) (code : R → Nat → Nat) (b : Nat) (ds : List (Draw R)) :=
  let cell := fun d : Draw R => code d.unit d.tick
  let total := pack b cell Draw.amount ds
  decide (demand Draw.amount ds < b) &&
    ds.all fun d => decide (total / b^cell d % b ≤ cap d.unit d.tick)

theorem checked [DecidableEq R] {cap : Supply R} {code : R → Nat → Nat} {b : Nat}
    {ds : List (Draw R)} (ok : test cap code b ds) : Fits cap ds := by
  apply check_iff.mp
  unfold check
  obtain ⟨safe,tests⟩ := Bool.and_eq_true_iff.mp ok
  apply List.all_eq_true.mpr
  intro d mem
  apply decide_eq_true
  have bound := of_decide_eq_true (List.all_eq_true.mp tests d mem)
  rw [digit _ _ _ (of_decide_eq_true safe)] at bound
  refine Nat.le_trans (demand_mono ?_) bound
  intro v _
  by_cases hit : v.unit = d.unit ∧ v.tick = d.tick
  · simp [hit.1,hit.2]
  simp [hit]

end Accelerando.Joint.Radix
