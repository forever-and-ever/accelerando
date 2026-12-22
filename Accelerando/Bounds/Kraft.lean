import Accelerando.Bounds.Mass
import Accelerando.Bounds.Cone

namespace Accelerando.Cone
open Mass

variable {n : Nat} {P A : Type} {seen : P → List (Fin n)} {due : P → Nat}
    {w : Weight n} {tree : Tree P A} {d b r : Nat}

def view (seen : P → List (Fin n)) (ports : List P) : Area n :=
  fun i => ∃ p ∈ ports, i ∈ seen p

/-- The price of an observation includes every input that could
    steer it. These are the only machine-specific obligations. -/
structure Tariff (due : P → Nat) (seen : P → List (Fin n)) (w : Weight n) : Prop where
  individual : ∀ p i, i ∈ seen p → w i ≤ 2^(due p)
  probe : ∀ t p ps, due p ≤ t → (∀ q ∈ ps, due q+4 ≤ t) →
    bill w (view seen (p::ps)) ≤ 2^t

theorem view_append (x y : List P) :
    view seen (x++y) = fun i => view seen x i ∨ view seen y i := by
  funext i
  simp [view,or_and_right,exists_or]

namespace Tree

def taps : Tree P A → List P
  | .fixed => []
  | .tap p ps => p::ps
  | .join l r _ _ => l.taps ++ r.taps

def steering : Tree P A → List P
  | .fixed => []
  | .tap _ ps => ps
  | .join l r _ _ => l.steering ++ r.steering

theorem included (x : Tree P A) : x.steering ⊆ x.taps := by
  induction x with
  | fixed => exact List.Subset.refl _
  | tap => exact List.subset_cons_of_subset _ (List.Subset.refl _)
  | join _ _ _ _ l r =>
    intro i mem
    rcases List.mem_append.mp mem with a|a
    · exact List.mem_append_left _ (l a)
    exact List.mem_append_right _ (r a)

def joins : Tree P A → Nat → Nat
  | .join l r _ _,k+1 => l.joins k+r.joins k+1
  | _,_ => 0

/-- A local certificate for the actual taps. A tariff can supply it,
    but no longer has to price every hypothetical tap. -/
def Paid (seen : P → List (Fin n)) (w : Weight n) (d : Nat) : Tree P A → Prop
  | .fixed => True
  | .tap p ps => bill w (view seen (p::ps)) ≤ 2^d
  | .join l r _ ps => ∃ t < d, Paid seen w t l ∧ Paid seen w t r ∧
    ∀ p ∈ ps, ∀ i ∈ seen p, w i ≤ 2^t

theorem Paid.later (h : tree.Paid seen w d) (le : d ≤ b) : tree.Paid seen w b := by
  cases tree with
  | fixed => trivial
  | tap => exact Nat.le_trans h (Nat.pow_le_pow_right (by decide) le)
  | join =>
    obtain ⟨t,lt,rest⟩ := h
    exact ⟨t,Nat.lt_of_lt_of_le lt le,rest⟩

theorem paid (p : Tariff due seen w) (h : tree.Ready due d) : tree.Paid seen w d := by
  induction tree generalizing d with
  | fixed => trivial
  | tap => exact p.probe d _ _ h.1 h.2
  | join _ _ _ _ left right =>
    obtain ⟨t,lt,a,b,aux⟩ := h
    exact ⟨t,lt,left a,right b,fun q m i hit =>
      Nat.le_trans (p.individual _ _ hit) (Nat.pow_le_pow_right (by decide) (aux q m))⟩

theorem taps_bound (h : tree.Paid seen w d) :
    bill w (view seen tree.taps) ≤ 2^d := by
  induction tree generalizing d with
  | fixed =>
    have e : view seen ([]) = fun _ => False := by funext i; simp [view]
    rw [taps,e]
    simp only [bill,if_false, const,Nat.mul_zero,Nat.zero_le]
  | tap => exact h
  | join l r _ _ left right =>
    obtain ⟨t,lt,a,b,_⟩ := h
    rw [taps,view_append]
    apply Nat.le_trans (union w _ _)
    apply Nat.le_trans (Nat.add_le_add (left a) (right b))
    simpa only [Nat.pow_succ,Nat.mul_two] using
      Nat.pow_le_pow_right (by decide : 0 < 2) lt

/-- Cut the binary tree after b levels. A low-weight leaf still
    consumes one place at the cut. -/
theorem kraft (h : tree.Paid seen w (d+b)) :
    2^d * (tree.joins b+1) + bill (excess w (2^d)) (view seen tree.taps) ≤ 2^(d+b) := by
  induction b generalizing tree with
  | zero =>
    have e : tree.joins 0 = 0 := by cases tree <;> rfl
    rw [e,Nat.zero_add,Nat.mul_one]
    exact clip (Nat.le_refl _) (taps_bound h)
  | succ b ih =>
    have leaf (no : tree.joins (b+1) = 0) :
        2^d * (tree.joins (b+1)+1) + bill (excess w (2^d)) (view seen tree.taps) ≤ 2^(d+(b+1)) := by
      rw [no,Nat.zero_add,Nat.mul_one]
      exact clip (Nat.pow_le_pow_right (by decide) (by omega)) (taps_bound h)
    cases tree with
    | fixed => exact leaf rfl
    | tap => exact leaf rfl
    | join l r _ _ =>
      obtain ⟨t,lt,a,c,_⟩ := h
      have less : t ≤ d+b := by omega
      have pay := Nat.add_le_add (ih (a.later less)) (ih (c.later less))
      have merge := union (excess w (2^d)) (view seen l.taps) (view seen r.taps)
      rw [taps,view_append,joins,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_one,
        ← Nat.add_assoc,Nat.pow_succ,Nat.mul_two]
      simp only [Nat.mul_add,Nat.mul_one] at pay
      omega

end Tree
end Accelerando.Cone
