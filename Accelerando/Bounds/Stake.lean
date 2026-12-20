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

end Expr

namespace Stake
open Expr

/-- Growth of a support whose first paid observation costs at most
    2^(s+1)−fee. All four operands, including hint providers, count. -/
def spread (s fee t : Nat) := if t ≤ s then 0 else (2^(s+1)-fee)*4^(t-(s+1))

theorem step (s fee t : Nat) : 4*spread s fee t ≤ spread s fee (t+1) := by
  by_cases free : t ≤ s
  · simp [spread,free]
  simp only [spread,if_neg free,if_neg (by omega : ¬ t+1 ≤ s),show
    t+1-(s+1) = (t-(s+1))+1 by omega,Nat.pow_succ,Nat.mul_left_comm,Nat.mul_comm]
  exact Nat.le_refl _

theorem covers {t : Nat} (fixed : fee ≤ 2^s) (above : s < t) :
    2^t ≤ fee + spread s fee t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases eq : t = s
    · subst t
      rw [spread,if_neg (by omega),Nat.sub_self,Nat.pow_zero,Nat.mul_one,Nat.pow_succ]
      omega
    have wide := step s fee t
    have le : s+1 ≤ t := by omega
    have := ih le
    have price := Nat.pow_le_pow_right (by decide : 0 < 2) le
    rw [Nat.pow_succ] at price ⊢
    omega

def Fits (s d fee : Nat) (due : P → Nat) (seen : P → List (Fin n)) (w : Weight n) :=
  ∀ t, s ≤ t → t ≤ d → ∀ p, due p ≤ t →
    fee + packet w seen p + 2*spread s fee (t-4) ≤ 2^t

theorem charged {t : Nat} (fixed : fee ≤ 2^s)
    (old : ∀ p, due p ≤ s → ∀ i ∈ seen p, w i = 0)
    (fits : Fits s d fee due seen w) (stop : t ≤ d)
    (e : Expr n c V S P A) (cost : e.ready due ≤ t) :
    e.support w seen ≤ spread s fee t := by
  induction e generalizing t with
  | lit => simp [Expr.support,Expr.exposed,view,bill,const]
  | read p l r _ _ left right =>
    by_cases early : t ≤ s
    · rw [Expr.support,Expr.clear old (Nat.le_trans cost early)]
      exact Nat.zero_le _
    rw [Expr.ready] at cost
    apply Nat.le_trans (Expr.load_sum w seen p l r)
    have price := fits t (by omega) stop p (by omega)
    have a := left (t := t-4) (by omega) (by omega)
    have b := right (t := t-4) (by omega) (by omega)
    have := covers fixed (by omega : s < t)
    omega
  | gate l r h g _ _ left right extra aux =>
    rw [Expr.ready] at cost
    have cut := Nat.le_trans (together w seen (h.exposed 0 ++ g.exposed 0)
        (l.exposed 0 ++ r.exposed 0)) (Nat.add_le_add (together _ _ _ _) (together _ _ _ _))
    refine Nat.le_trans cut ?_
    have lim := Nat.add_le_add
        (Nat.add_le_add (extra (t := t-1) (by omega) (by omega)) (aux (t := t-1) (by omega) (by omega)))
        (Nat.add_le_add (left (t := t-1) (by omega) (by omega)) (right (t := t-1) (by omega) (by omega)))
    unfold Expr.support at lim
    have inc := step s fee (t-1)
    rw [show t-1+1 = t by omega] at inc
    omega

theorem build {V S A : Type} {c : Nat}
    (fixed : fee ≤ 2^s)
    (old : ∀ p, due p ≤ s → ∀ i ∈ seen p, w i = 0)
    (fits : Fits s d fee due seen w) :
    Stake (c := c) (S := S) (V := V) (A := A) s d fee due seen w := by
  refine ⟨fixed,old,fun t low high p inTime a b left right => ?_⟩
  have bound := Expr.load_sum w seen p a b
  have one := charged fixed old fits (t := t-4) (by omega) a (by omega)
  have two := charged fixed old fits (t := t-4) (by omega) b (by omega)
  have := fits t low high p inTime
  omega

theorem free {V S A : Type} {c : Nat} (x : Input n c V)
    (margin : Margin (s+1) due seen w) :
    Stake (c := c) (S := S) (V := V) (A := A) s d 0 due seen w := by
  refine ⟨Nat.zero_le _,fun p early => ?_,fun t _ _ p time l r left right => ?_⟩
  · have := margin.floor p
    omega
  let e := Expr.read p l r (fun _ _ _ => []) (fun a _ _ => a)
  have price := (e.pay margin x).later (show e.ready due ≤ t by unfold e; rw [Expr.ready]; omega)
  rw [Nat.zero_add]
  exact price

end Stake
end Accelerando.Spur
