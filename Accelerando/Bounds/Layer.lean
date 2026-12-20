import Accelerando.Bounds.Cone

namespace Accelerando.Cone

/-- One column of an observation experiment. Arrival at the cut
    costs one of the two credits needed to expose a row. -/
structure Layer {P R : Type} [DecidableEq R] (due : P → Nat) (cut : Nat)
    (seen : P → List R) (base : List R) : Prop where
  past : ∀ p, due p < cut → ∀ i ∈ seen p, 2 ≤ base.count i
  edge : ∀ p, due p ≤ cut → seen p ⊆ base
  one : ∀ p, due p ≤ cut → (seen p).length ≤ 1
  later : ∀ k p, due p ≤ cut+(k+1) → 2*(seen p).length ≤ 2^(k+1)

namespace Tree
variable {P A R : Type} {due : P → Nat} {cut k : Nat}
    {seen : P → List R} {base : List R} {tree other : Tree P A}

def charge (seen : P → List R) : Nat → Tree P A → List R
  | 0, .tap p _ => seen p
  | _+1, .tap p _ => seen p ++ seen p
  | k+1, .join l r _ _ => l.charge seen k ++ r.charge seen k
  | _, _ => []

variable [DecidableEq R]

theorem price (h : Layer due cut seen base) (early : tree.Ready due (cut+k)) :
    (tree.charge seen k).length ≤ 2^k := by
  induction k generalizing tree with
  | zero =>
    cases tree with
    | tap p _ => exact h.one p early.1
    | _ => exact Nat.zero_le _
  | succ k ih =>
    cases tree with
    | fixed => exact Nat.zero_le _
    | tap p _ =>
      simpa only [charge,List.length_append,← Nat.two_mul] using h.later k p early.1
    | join l r _ _ =>
      obtain ⟨t,lt,left,right,_⟩ := early
      have le : t ≤ cut+k := by omega
      rw [charge,List.length_append,Nat.pow_succ,Nat.mul_two]
      exact Nat.add_le_add (ih (left.weaken le)) (ih (right.weaken le))

variable {moved : P → Prop} {i : R}

theorem before (h : Layer due cut seen base)
    (detect : ∀ p, moved p → i ∈ seen p)
    {d : Nat} (lt : d < cut) (early : tree.Ready due d)
    (rift : tree.Rift moved other) : 2 ≤ base.count i := by
  obtain ⟨p,hp,t⟩ := cause early rift
  exact h.past p (Nat.lt_of_le_of_lt t lt) i (detect _ hp)

/-- Every distinguishing path either crosses the cut or consumes a
    hint. A probe's address can depend on arbitrary earlier work. -/
theorem pays [Inhabited A] (h : Layer due cut seen base)
    (detect : ∀ p, moved p → i ∈ seen p)
    (short : k < 4) (early : tree.Ready due (cut+k)) (rift : tree.Rift moved other)
    (same : tree.note k = other.note k) : 2 ≤ base.count i + (tree.charge seen k).count i := by
  induction tree generalizing other k with
  | fixed => contradiction
  | tap p ps =>
    rcases rift with now | ⟨q,hq,prior⟩
    · have pay := detect p now
      have nz := List.count_pos_iff.mpr pay
      cases k with
      | zero =>
        have also := List.count_pos_iff.mpr (h.edge p early.1 pay)
        rw [charge]
        omega
      | succ k => rw [charge,List.count_append]; omega
    have t := early.2 q hq
    have paid := h.past q (by omega) i (detect q prior)
    omega
  | join l r a ps left right =>
    obtain ⟨t,lt,le,re,aux⟩ := early
    cases other with
    | join u v b qs =>
      cases k with
      | zero =>
        suffices 2 ≤ base.count i by omega
        rcases rift with ⟨_,p,hp,old⟩ | dl | dr
        · exact h.past p (Nat.lt_of_le_of_lt (aux p hp) lt) i (detect p old)
        · exact before h detect lt le dl
        exact before h detect lt re dr
      | succ k =>
        change (a,l.note k,r.note k) = (b,u.note k,v.note k) at same
        obtain ⟨rfl,rest⟩ := Prod.mk.inj same
        obtain ⟨x,y⟩ := Prod.mk.inj rest
        rw [charge,List.count_append]
        have e : t ≤ cut+k := by omega
        rcases rift with ⟨ne,_⟩ | dl | dr
        · exact False.elim (ne rfl)
        · have := left (by omega) (le.weaken e) dl x; omega
        have := right (by omega) (re.weaken e) dr y
        omega
    | _ => contradiction

end Tree
end Accelerando.Cone
