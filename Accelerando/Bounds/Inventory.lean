import Accelerando.Core.Multiplicity

namespace Accelerando

/-- Two resources: destinations touched, and whole payloads made.
    Minted values are reusable. Reconstructing from partial updates
    may dispense with a whole-value mint. -/
structure Inventory (K V : Type) where
  touches : List K
  mints : List V

namespace Inventory
variable {K V : Type} [DecidableEq K]
    {stock : V → Prop} {fresh : V → V → Prop} {x y z : K → V} {r s : Inventory K V}

structure Covers (r : Inventory K V) (stock : V → Prop) (fresh : V → V → Prop)
    (x y : K → V) : Prop where
  frame : ∀ k, k ∉ r.touches → x k = y k
  single : ∀ k, r.touches.count k = 1 → fresh (x k) (y k) → stock (y k) ∨ y k ∈ r.mints

def join (r s : Inventory K V) : Inventory K V :=
  ⟨r.touches ++ s.touches,r.mints ++ s.mints⟩

/-- No disjointness hypothesis. The second block may even be
    given every value minted by the first for free. -/
theorem Covers.join (left : r.Covers stock fresh x y)
    (right : s.Covers (fun v => stock v ∨ v ∈ r.mints) fresh y z) :
    (r.join s).Covers stock fresh x z := by
  constructor
  · intro k h
    rw [Inventory.join,List.mem_append] at h
    exact (left.frame k (fun f => h (.inl f))).trans (right.frame k fun f => h (.inr f))
  intro k single hit
  simp only [Inventory.join,List.count_append] at single
  simp only [Inventory.join,List.mem_append,← or_assoc]
  by_cases h : r.touches.count k = 0
  · rw [left.frame k (List.count_eq_zero.mp h)] at hit
    exact right.single k (by omega) hit
  have keep := right.frame k (List.count_eq_zero.mp (by omega))
  rw [← keep] at hit ⊢
  exact .inl (left.single k (by omega) hit)

/-- The adversary needs novel, pairwise distinct target values, not
    distinct *source* locations. -/
structure Rich (keys : List K) (stock : V → Prop) (fresh : V → V → Prop)
    (x y : K → V) : Prop where
  separate : (keys.map y).Nodup
  novel : ∀ k ∈ keys, ¬stock (y k)
  changed : ∀ k ∈ keys, x k ≠ y k
  total : ∀ k ∈ keys, fresh (x k) (y k)

structure Cut (n w m : Nat) : Prop where
  stores : n ≤ w
  combined : 2*n ≤ w + m

theorem Covers.cut (paid : r.Covers stock fresh x y) {keys : List K}
    (h : Rich keys stock fresh x y) : Cut keys.length r.touches.length r.mints.length := by
  classical
  have touch (i : K) (hi : i ∈ keys) : i ∈ r.touches :=
    Classical.byContradiction fun miss => h.changed i hi (paid.frame i miss)
  have unique : keys.Nodup :=
    (List.pairwise_map.mp h.separate).imp fun ne eq => ne (congrArg y eq)
  have one := unique.length_le_of_subset touch
  let values := keys.map y
  have bill : ∀ v, (values ++ values).count v ≤ (r.touches.map y ++ r.mints).count v := by
    intro v
    rw [List.count_append,List.count_append,show values = keys.map y from rfl,h.separate.count]
    split
    · next present =>
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp present
      have lo := List.count_pos_iff.mpr (touch i hi)
      have hi' := copies r.touches y i
      by_cases single : r.touches.count i = 1
      · have := List.count_pos_iff.mpr ((paid.single i single (h.total i hi)).resolve_left (h.novel i hi))
        omega
      omega
    exact Nat.zero_le _
  have two := multiplicity _ _ bill
  simp only [values,List.length_append,List.length_map] at two
  exact ⟨one,by omega⟩

variable {n w m : Nat}

theorem Cut.increase (h : Cut n w m) {u v : Nat} (a : w ≤ u) (b : m ≤ v) : Cut n u v :=
  ⟨Nat.le_trans h.stores a,Nat.le_trans h.combined (Nat.add_le_add a b)⟩

theorem Cut.excess (h : Cut n w m) {a b : Nat} (order : b ≤ a) :
    w*a + m*b = n*(a+b) + (w-n)*(a-b) + (w+m-2*n)*b := by
  have owe := Nat.mul_le_mul_right b h.combined
  have pay := Nat.mul_le_mul_right (a-b) h.stores
  have base := Nat.mul_le_mul_left n order
  have spent := Nat.mul_le_mul_left w order
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm 2] at owe
  rw [Nat.mul_sub,Nat.mul_sub] at pay
  rw [Nat.mul_add,Nat.sub_mul,Nat.mul_sub,Nat.mul_sub,Nat.sub_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm 2]
  omega

/-- The two extreme trades are n writes with n mints, or 2n
    writes and no mints. -/
theorem Cut.price (h : Cut n w m) (a b : Nat) : n*(a+min a b) ≤ w*a + m*b := by
  let t := min a b
  have lo := Nat.mul_le_mul_right (a-t) h.stores
  have sum := Nat.mul_le_mul_right t h.combined
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm 2] at sum
  rw [Nat.mul_sub,Nat.mul_sub] at lo
  have wl := Nat.mul_le_mul_left w (show t ≤ a from Nat.min_le_left a b)
  have l := Nat.mul_le_mul_left n (show t ≤ a from Nat.min_le_left a b)
  have r := Nat.mul_le_mul_left m (show t ≤ b from Nat.min_le_right a b)
  rw [Nat.mul_add]
  dsimp only [t] at *
  omega

theorem Cut.rigid (h : Cut n w m) {a b : Nat} (costly : b < a)
    (tight : w*a + m*b ≤ n*(a+b)) : w = n ∧ (0 < b → m = n) := by
  have lower := Nat.mul_le_mul_right b h.combined
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm 2] at lower
  rw [Nat.mul_add] at tight
  have eq : w = n := by
    have := h.stores
    by_cases q : n < w
    · have step := Nat.mul_lt_mul_of_pos_right q (show 0 < a-b from by omega)
      rw [Nat.mul_sub,Nat.mul_sub] at step
      omega
    omega
  subst w
  refine ⟨rfl,fun pos => ?_⟩
  have := Nat.le_of_mul_le_mul_right (show m*b ≤ n*b by omega) pos
  have := h.combined
  omega

end Inventory
end Accelerando
