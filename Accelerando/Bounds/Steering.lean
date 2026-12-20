import Accelerando.Bounds.Spur

namespace Accelerando.Spur
open Mass Cone

variable {n c b k : Nat} {P V S A : Type} {due : P → Nat}
    {seen : P → List (Fin n)} {w : Weight n}

noncomputable def packet (w : Weight n) (seen : P → List (Fin n)) (p : P) := bill w (view seen [p])

theorem contains {p : P} {i : Fin n} (hit : i ∈ seen p) : w i ≤ packet w seen p :=
  Nat.le_trans (Nat.le_of_eq (single _ _).symm)
    (larger _ fun _ eq => ⟨p,List.mem_cons_self,eq.symm ▸ hit⟩)

/-- Sufficient margins for two-operand addressing, with four ticks
    between taking an address and receiving its reply. -/
structure Margin (b : Nat) (due : P → Nat) (seen : P → List (Fin n)) (w : Weight n) : Prop where
  floor : ∀ p, b ≤ due p
  individual : ∀ p, packet w seen p ≤ 2^(due p)
  early : ∀ p, due p ≤ b+4 → packet w seen p ≤ 14 * 2^b
  next : ∀ p, due p ≤ b+5 → packet w seen p ≤ 26 * 2^b
  last : ∀ p, packet w seen p ≤ 32 * 2^b
  limit : total w ≤ 256 * 2^b

namespace Expr
variable {e : Expr n c V S P A} {t : Nat}

theorem span (e : Expr n c V S P A) (u v : P → Nat) (offset : Nat) :
    e.ready (fun p => max (u p+offset) (v p)) ≤
      max (e.ready u + offset) (e.ready v) := by
  induction e with
  | lit => simp [ready]
  | read _ _ _ _ _ left right => rw [ready,ready,ready]; omega
  | gate _ _ _ _ _ l r h => rw [ready,ready,ready]; omega

noncomputable def support (w : Weight n) (seen : P → List (Fin n)) (e : Expr n c V S P A) :=
  bill w (view seen (e.exposed 0))

private theorem bare (m : Margin b due seen w) (short : e.ready due < b) :
    support w seen e = 0 := by
  have none : e.exposed 0 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    exact fun p mem => Nat.not_lt_of_ge (m.floor p)
      (Nat.lt_of_le_of_lt (observed due e p mem) short)
  have empty : view seen [] = fun _ => False := by funext i; simp [view]
  simp only [support,none,empty,bill,if_false,const,Nat.mul_zero]

private theorem together (w : Weight n) (seen : P → List (Fin n)) (xs ys : List P) :
    bill w (view seen (xs ++ ys)) ≤ bill w (view seen xs) + bill w (view seen ys) := by
  rw [view_append]; exact union _ _ _

private theorem load_sum (w : Weight n) (seen : P → List (Fin n)) (p : P)
    (l r : Expr n c V S P A) :
    bill w (view seen (p :: (l.exposed 0 ++ r.exposed 0))) ≤
      packet w seen p + (support w seen l + support w seen r) :=
  Nat.le_trans (together w seen [p] _) (Nat.add_le_add_left (together _ _ _ _) _)

/-- A three-source gate can multiply the size of a support by three
    per tick. This argument charges even the hints we will reveal. -/
theorem near (m : Margin b due seen w) (low : k < 4) (cost : e.ready due ≤ b+k) :
    support w seen e ≤ 3^k * 2^b := by
  induction e generalizing k with
  | lit => simp [support,exposed,view,bill,const]
  | read p l r _ _ _ _ =>
    rw [ready] at cost
    have early := Nat.le_trans (m.individual p) (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show due p ≤ b+k by omega))
    have cap : 2^(b+k) ≤ 3^k * 2^b := by
      rw [Nat.add_comm,Nat.pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    refine Nat.le_trans (load_sum w seen p l r) ?_
    rw [bare (e := l) m (by omega),bare (e := r) m (by omega)]
    omega
  | gate l r h _ _ left right extra =>
    rw [ready] at cost
    cases k with
    | zero =>
      have off := bare (e := l) m (by omega)
      have also := bare (e := r) m (by omega)
      have third := bare (e := h) m (by omega)
      refine Nat.le_trans (together w seen (h.exposed 0) (l.exposed 0 ++ r.exposed 0)) ?_
      have sum := together w seen (l.exposed 0) (r.exposed 0)
      unfold support at off also third
      omega
    | succ k =>
      have tail := Nat.add_le_add (left (k := k) (by omega) (by omega))
        (right (k := k) (by omega) (by omega))
      refine Nat.le_trans (together w seen (h.exposed 0) (l.exposed 0 ++ r.exposed 0)) ?_
      have cut := Nat.add_le_add (extra (k := k) (by omega) (by omega))
        (Nat.le_trans (together w seen (l.exposed 0) (r.exposed 0)) tail)
      unfold support at cut
      rw [Nat.pow_succ,Nat.mul_right_comm]
      omega

theorem pay (m : Margin b due seen w) (x : Input n c V) (e : Expr n c V S P A) :
    (e.wire x).Paid seen w (e.ready due) := by
  induction e with
  | lit => trivial
  | gate l r h _ _ left right _ =>
    rw [wire,ready]
    refine ⟨_,Nat.lt_succ_self _,left.later (by omega),right.later (by omega),?_⟩
    intro p mem i hit
    have wait := observed due h p mem
    exact Nat.le_trans (contains hit) (Nat.le_trans (m.individual p)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  | read p l r _ _ _ _ =>
    let time := max (due p) (max (l.ready due) (r.ready due) + 4)
    change bill w (view seen (p :: (l.exposed 0 ++ r.exposed 0))) ≤ 2^time
    have dueBy : due p ≤ time := Nat.le_max_left _ _
    have inputs : max (l.ready due) (r.ready due) + 4 ≤ time := Nat.le_max_right _ _
    by_cases late : b+8 ≤ time
    · have limit : ∀ u, bill w u ≤ total w := fun _ => mono (by intro i; split <;> omega)
      exact Nat.le_trans (limit _) (Nat.le_trans m.limit (Nat.le_trans
        (by rw [Nat.add_comm b 8,Nat.pow_add]; exact Nat.le_refl _ : 256 * 2^b ≤ 2^(b+8))
        (Nat.pow_le_pow_right (by decide) late)))
    apply Nat.le_trans (load_sum w seen p l r)
    by_cases soon : time < b+4
    · rw [bare (e := l) m (by omega),bare (e := r) m (by omega),Nat.add_zero]
      exact Nat.le_trans (m.individual p) (Nat.pow_le_pow_right (by decide) dueBy)
    have cap (i : Nat) (e : time = b+(4+i)) :
        packet w seen p + (3^i * 2^b + 3^i * 2^b) ≤ 2^time := by
      rw [e,Nat.add_comm b,Nat.pow_add]
      have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases cases with rfl|rfl|rfl|rfl
      · have := m.early p (by omega); omega
      · have := m.next p (by omega); omega
      · have := m.last p; omega
      have := m.last p; omega
    let k := time-(b+4)
    refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add
      (near (e := l) (k := k) m (by unfold k; omega) (by unfold k; omega))
      (near (e := r) (k := k) m (by unfold k; omega) (by unfold k; omega))) _)
      (cap k (by unfold k; omega))

end Expr
end Accelerando.Spur
