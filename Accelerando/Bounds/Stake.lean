import Accelerando.Bounds.Steering

namespace Accelerando.Spur
open Cone Mass

variable {n c d s b k fee : Nat} {P V S A : Type} {x : Input n c V}
    {u : Replies n c P} {due : P → Nat} {seen : P → List (Fin n)} {w : Weight n}

/-- Reserve one place per complete tap. The retained rows of a pair
    or of a steering set need not each buy an entire place. -/
structure Stake {c : Nat} {S V A : Type} (s d fee : Nat) (due : P → Nat) (seen : P → List (Fin n))
    (w : Weight n) : Prop where
  place : fee ≤ 2^s
  old : ∀ p, due p ≤ s → ∀ i ∈ seen p, w i = 0
  tap : ∀ t, s ≤ t → t ≤ d → ∀ p, due p ≤ t →
    ∀ l r : Expr n c V S P A, l.ready due + 4 ≤ t → r.ready due + 4 ≤ t →
      fee + bill w (view seen (p :: (l.exposed 0 ++ r.exposed 0))) ≤ 2^t

namespace Expr

theorem clear {e : Expr n c V S P A}
    (old : ∀ p, due p ≤ s → ∀ i ∈ seen p, w i = 0)
    (ready : e.ready due ≤ s) : bill w (view seen (e.exposed 0)) = 0 := by
  have blank (i) (yes : view seen (e.exposed 0) i) : w i = 0 := by
    obtain ⟨p,mem,on⟩ := yes
    exact old p (Nat.le_trans (observed due e p mem) ready) _ on
  classical
  have eq : (fun i => if view seen (e.exposed 0) i then w i else 0) = fun _ => 0 := by
    funext i
    split
    · exact blank i (by assumption)
    rfl
  rw [bill,eq,const,Nat.mul_zero]

private theorem base (e : Expr n c V S P A) (x : Input n c V)
    (law : Stake (c := c) (S := S) (V := V) (A := A) s d fee due seen w)
    (ready : e.ready due ≤ s) :
    fee * ((e.wire x).joins 0+1) + bill w (view seen (e.exposed 0)) ≤ 2^s := by
  have no : (e.wire x).joins 0 = 0 := by cases e.wire x <;> rfl
  rw [clear law.old ready,no,Nat.zero_add,Nat.mul_one,Nat.add_zero]
  exact law.place

/-- Cut b levels down. At the last layer the hint is not revealed
    but all its sources are cheap enough to leave in place. -/
theorem stake (e : Expr n c V S P A) (x : Input n c V)
    (law : Stake (c := c) (S := S) (V := V) (A := A) s d fee due seen w)
    (cap : s+b ≤ d) (cost : e.ready due ≤ s+b) :
    fee * ((e.wire x).joins b+1) +
      bill w (view seen (e.exposed (b-1))) ≤ 2^(s+b) := by
  induction b generalizing e with
  | zero => exact base e x law cost
  | succ b ih =>
    have place := Nat.le_trans law.place
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right s (b+1)))
    cases e with
    | lit =>
      simpa [wire,Tree.joins,exposed,view,bill,const] using place
    | read p l r a f =>
      rw [ready] at cost
      simp only [wire,Tree.joins,exposed,Nat.zero_add,Nat.mul_one]
      exact law.tap _ (by omega) cap p (by omega) l r (by omega) (by omega)
    | gate l r h g _ _ =>
      rw [ready] at cost
      have earn := Nat.add_le_add (ih l (by omega) (by omega)) (ih r (by omega) (by omega))
      have bound := together w seen (l.exposed (b-1)) (r.exposed (b-1))
      rw [wire,Tree.joins,show s+(b+1) = (s+b)+1 by omega,Nat.pow_succ,Nat.mul_two]
      simp only [Nat.mul_add,Nat.mul_one] at earn ⊢
      rw [Nat.add_sub_cancel]
      cases b with
      | succ b =>
        rw [exposed]
        simp only [Nat.add_sub_cancel] at bound earn
        omega
      | zero =>
        rw [exposed]
        have side := together w seen (h.exposed 0 ++ g.exposed 0) (l.exposed 0 ++ r.exposed 0)
        have quiet := together w seen (h.exposed 0) (g.exposed 0)
        rw [clear (e := h) law.old (by omega),clear (e := g) law.old (by omega)] at quiet
        simp only [Nat.zero_sub] at bound earn
        omega

theorem missing {e : Expr n c V S P A}
    (law : Stake (c := c) (S := S) (V := V) (A := A) s d fee due seen w)
    (cost : e.ready due ≤ d) (depth : s + (k+1) = d)
    (short : 2^d < fee*((e.wire x).joins (k+1) + 1) + total w) :
    ∃ i, ¬view seen (e.exposed k) i := by
  apply Classical.byContradiction
  intro no
  have all : ∀ i, view seen (e.exposed k) i := fun i =>
    Classical.byContradiction fun absent => no ⟨i,absent⟩
  have charged := e.stake x law (Nat.le_of_eq depth) (Nat.le_trans cost (Nat.le_of_eq depth.symm))
  rw [depth,Nat.add_sub_cancel,bill] at charged
  simp only [all,if_true] at charged
  exact Nat.not_le_of_gt short charged

theorem support_price {e : Expr n c V S P A}
    (zero : ∀ p, due p ≤ s → ∀ i ∈ seen p, w i = 0)
    (limit : ∀ p, due p ≤ s+1 → packet w seen p ≤ 2^(s+1))
    (cost : e.ready due ≤ s+1) : support w seen e ≤ 2^(s+1) := by
  cases e with
  | lit => simp [support,exposed,view,bill,const]
  | read p l r _ _ =>
    rw [ready] at cost
    refine Nat.le_trans (load_sum w seen p l r) ?_
    unfold support
    rw [clear (e := l) zero (by omega),clear (e := r) zero (by omega),Nat.add_zero]
    exact limit p (by omega)
  | gate l r h g _ _ =>
    rw [ready] at cost
    have bound := Nat.le_trans (together w seen (h.exposed 0 ++ g.exposed 0)
      (l.exposed 0 ++ r.exposed 0)) (Nat.add_le_add (together _ _ _ _) (together _ _ _ _))
    rw [clear (e := h) zero (by omega),clear (e := g) zero (by omega),
      clear (e := l) zero (by omega),clear (e := r) zero (by omega)] at bound
    exact Nat.le_trans bound (Nat.zero_le _)

end Expr

/-- The first four ticks beyond the base have free steering. At the
    fifth each operand can contribute at most one non-free reply. -/
theorem Stake.build {V S A : Type} {c : Nat}
    (fixed : fee ≤ 2^s)
    (old : ∀ p, due p ≤ s → ∀ i ∈ seen p, w i = 0)
    (simple : ∀ t, s ≤ t → t ≤ d → ∀ p, due p ≤ t →
      fee + packet w seen p + (if s+4 < t then 2^(s+1)*2 else 0) ≤ 2^t)
    (quiet : d ≤ s+5) :
    Stake (c := c) (S := S) (V := V) (A := A) s d fee due seen w := by
  refine ⟨fixed,old,fun t low high p inTime a b left right => ?_⟩
  have bound := Expr.load_sum w seen p a b
  refine Nat.le_trans (Nat.add_le_add_left bound _) (Nat.le_trans ?_ (simple t low high p inTime))
  rw [← Nat.add_assoc]
  apply Nat.add_le_add_left
  split
  · next paid =>
    have limit (p) (short : due p ≤ s+1) : packet w seen p ≤ 2^(s+1) := by
      have := simple (s+1) (by omega) (by omega) p short
      omega
    rw [Nat.mul_two]
    exact Nat.add_le_add (Expr.support_price old limit (by omega)) (Expr.support_price old limit (by omega))
  unfold Expr.support
  rw [Expr.clear (e := a) old (by omega),Expr.clear (e := b) old (by omega)]
  exact Nat.zero_le _

end Accelerando.Spur
