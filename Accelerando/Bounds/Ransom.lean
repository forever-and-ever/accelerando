import Accelerando.ISA.AArch64.Inventory
import Accelerando.Bounds.Dictation

namespace Accelerando.AArch64.Anvil
open Spur

variable {n c f z d i j l : Nat} {S V A B : Type}
    {x y : Input n c V} {e : Signal n c V S A}
    {s : Terms n c V S A}

variable [Inhabited A]

def stamp (x : Input n c V) : Signal n c V S A → A
  | .gate _ _ a b h _ => h (a.eval x) (b.eval x)
  | _ => default

/-- A physical definition contributes at most one hint, irrespective
    of the number of times it occurs in a later expression. -/
theorem printed (p : Code n c V S A B) (h : Same s x y)
    (hit : (skim l x p i s).gates[j]? = some e)
    (eq : ((skim l x p i s).gates.take (j+1)).map (stamp x) =
          ((skim l x p i s).gates.take (j+1)).map (stamp y)) :
    e.wire x = e.wire y := by
  induction p generalizing i j s with
  | ret => simp [skim] at hit
  | load g next ih =>
    by_cases old : l ≤ i
    · rw [closed old] at hit; simp at hit
    simp only [skim,if_pos (Nat.lt_of_not_ge old),Book.load] at hit eq
    exact ih (h.load g i) hit eq
  | test a b pick next ih =>
    by_cases old : l ≤ i
    · rw [closed old] at hit; simp at hit
    simp only [skim,if_pos (Nat.lt_of_not_ge old),Book.fork] at hit eq
    exact ih _ h hit eq
  | op g next ih =>
    by_cases old : l ≤ i
    · rw [closed old] at hit; simp at hit
    simp only [skim,if_pos (Nat.lt_of_not_ge old),Book.gate,List.take_succ_cons,List.map_cons] at hit eq
    obtain ⟨tip,tail⟩ := List.cons.inj eq
    have ok := h.op g (by simpa [Gate.assign,put,stamp] using tip)
    cases j with
    | zero =>
      have val : g.assign s g.dst = e := Option.some.inj hit
      rw [← val]
      exact ok _
    | succ j => exact ih ok hit tail
  | fuse g next ih =>
    by_cases old : l ≤ i
    · rw [closed old] at hit; simp at hit
    simp only [skim,if_pos (Nat.lt_of_not_ge old),Book.gate,List.take_succ_cons,List.map_cons] at hit eq
    have ok := h.fuse g
    cases j with
    | zero =>
      have val : g.assign s g.dst = e := Option.some.inj hit
      rw [← val]
      exact ok _
    | succ j => exact ih ok hit (List.cons.inj eq).2

/-- Disjoint intervals for all possible last writers in the prefix.
    No rounding of the union to a power of two. -/
def menu (f z : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => menu f z i + f^min (i+1) (z-2)

theorem menu.le (f z : Nat) (h : i ≤ j) : menu f z i ≤ menu f z j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [menu]; exact Nat.le_add_right_of_le ih

def ransom (hint : Census.Code A f) (gs : List (Signal n c V S A))
    (e : Signal n c V S A) (x : Input n c V) (z d i : Nat) :=
  menu f z i +
    if i+1 ≤ z-2 then hint.pack ((gs.take (i+1)).map (stamp x)) 0
    else ((hint.array _).rank ((e.wire x).broadcast z d)).val

variable (hint : Census.Code A f) {gs : List (Signal n c V S A)}
    {other : Signal n c V S A}

theorem ransom.bound (i z d : Nat) :
    ransom hint gs e x z d i < menu f z (i+1) := by
  rw [ransom,menu]
  apply Nat.add_lt_add_left
  split
  · next small =>
    rw [Nat.min_eq_left small]
    have price := hint.capacity (show 0 < 1 by decide) ((gs.take (i+1)).map (stamp x))
    rw [Nat.mul_one,List.length_map,List.length_take] at price
    by_cases pos : 0 < f
    · exact Nat.lt_of_lt_of_le price (Nat.pow_le_pow_right pos (Nat.min_le_left ..))
    have := (hint.rank default).isLt
    omega
  next large =>
    rw [Nat.min_eq_right (by omega)]
    exact Fin.isLt _

theorem ransom.index (same : ransom hint gs e x z d i = ransom hint gs other y z d j) : i = j := by
  have left := ransom.bound (e := e) (x := x) (gs := gs) hint i z d
  have right := ransom.bound (e := other) (x := y) (gs := gs) hint j z d
  rcases Nat.lt_trichotomy i j with h|h|h
  · have := Nat.lt_of_lt_of_le left (menu.le f z h)
    rw [same,ransom] at this
    omega
  · exact h
  have := Nat.lt_of_lt_of_le right (menu.le f z h)
  rw [← same,ransom] at this
  omega

theorem ransom.unique (p : Code n c V S A B) (r : File S)
    (book : gs = (skim l x p 0 (Expr.lit ∘ r)).gates)
    (a : gs[i]? = some e) (b : gs[j]? = some other)
    (same : ransom hint gs e x z d i = ransom hint gs other y z d j) :
    e = other ∧ (e.wire x).broadcast z d = (other.wire y).broadcast z d := by
  have idx := ransom.index hint same
  subst j
  have val := Option.some.inj (a.symm.trans b)
  subst other
  refine ⟨rfl,?_⟩
  simp only [ransom,Nat.add_right_inj] at same
  split at same
  · have tips := hint.unique (by simp only [List.length_map]) same
    rw [book] at a tips
    have eq := printed p (x := x) (y := y) (s := Expr.lit ∘ r) (fun _ => rfl) a tips
    rw [eq]
  have decoded := congrArg (hint.array (z-2)).read (Fin.ext same)
  simpa only [Census.Code.left] using decoded

end Accelerando.AArch64.Anvil
