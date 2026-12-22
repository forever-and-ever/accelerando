import Std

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

end Inventory
end Accelerando
