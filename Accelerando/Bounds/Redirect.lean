import Accelerando.Bounds.Layer

namespace Accelerando.Cone
open Census

/-- The decision nearest the return is first. A decision can steer
    the rest of the computation with a full-width value. -/
structure Roots (P A : Type) where
  answer : Tree P A
  decisions : List (Tree P A) := []

namespace Roots
variable {P A R : Type} {due : P → Nat} {cut : Nat}
    {seen : P → List R} {base : List R} {x y : Roots P A}

structure Ready (due : P → Nat) (finish : Nat) (x : Roots P A) : Prop where
  output : x.answer.Ready due finish
  branch : ∀ i t, x.decisions[i]? = some t →
    i+2 ≤ finish ∧ t.Ready due (finish-(i+2))

def Separate (moved : P → Prop) (x y : Roots P A) :=
  x.answer.Rift moved y.answer ∨ ∃ (i : Nat) (a b : Tree P A), x.decisions[i]? = some a ∧
    y.decisions[i]? = some b ∧ Tree.Rift moved a b

def nth (x : Roots P A) (i : Nat) := x.decisions[i]?.getD .fixed

def invoice (seen : P → List R) (base : List R) (x : Roots P A) :=
  base ++ x.answer.charge seen 3 ++ (x.nth 0).charge seen 1 ++ (x.nth 1).charge seen 0

theorem Ready.count (h : x.Ready due (cut+3)) : x.decisions.length < cut+3 := by
  by_cases lt : cut+2 < x.decisions.length
  · have := (h.branch (cut+2) _ (List.getElem?_eq_getElem lt)).1
    omega
  omega

theorem Ready.last (h : x.Ready due (cut+3)) {i : Nat} (lt : i ≤ 1) :
    (x.nth i).Ready due (cut+(1-i)) := by
  unfold nth
  cases e : x.decisions[i]? with
  | none => trivial
  | some t => exact (h.branch i t e).2.weaken (by omega)

theorem eleven [DecidableEq R] (h : Layer due cut seen base)
    (early : x.Ready due (cut+3)) :
    (x.invoice seen base).length ≤ base.length+11 := by
  have a := Tree.price h early.output
  have b := Tree.price h (early.last (i := 0) (by decide))
  have c := Tree.price h (early.last (i := 1) (by decide))
  simp only [Nat.sub_zero,Nat.sub_self] at b c
  simp only [invoice,List.length_append]
  omega

abbrev Message (A : Type) (cut : Nat) := Fin (cut+3) × Note A 3 × Note A 1

variable [Inhabited A]

def notice (h : x.Ready due (cut+3)) : Message A cut :=
  (⟨x.decisions.length,h.count⟩,x.answer.note 3,(x.nth 0).note 1)

theorem pays [DecidableEq R] {moved : P → Prop} {i : R} {due' : P → Nat}
    (h : Layer due cut seen base) (detect : ∀ p, moved p → i ∈ seen p)
    (early : x.Ready due (cut+3)) (other : y.Ready due' (cut+3))
    (separate : Separate moved x y) (same : notice early = notice other) :
    2 ≤ (x.invoice seen base).count i := by
  have hints := Prod.mk.inj (Prod.mk.inj same).2
  simp only [invoice,List.count_append]
  rcases separate with root | ⟨j,a,b,ha,hb,edge⟩
  · have := Tree.pays h detect (by decide : 3 < 4) early.output root hints.1
    omega
  have atX : x.nth j = a := by rw [nth,ha]; rfl
  have atY : y.nth j = b := by rw [nth,hb]; rfl
  rw [← atX,← atY] at edge
  by_cases one : j = 0
  · subst j
    have := Tree.pays h detect (by decide : 1 < 4)
      (early.last (i := 0) (by decide)) edge hints.2
    omega
  by_cases two : j = 1
  · subst j
    have := Tree.pays h detect (by decide : 0 < 4)
      (early.last (i := 1) (by decide)) edge (Subsingleton.elim (α := Fin 1) _ _)
    omega
  obtain ⟨room,ready⟩ := early.branch _ _ ha
  rw [atX] at edge
  have := Tree.before h detect (by omega : cut+3-(j+2) < cut) ready edge
  omega

end Roots
end Accelerando.Cone
