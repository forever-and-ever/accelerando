import Accelerando.Bounds.Dictation
import Accelerando.Bounds.Resist

namespace Accelerando.AArch64.Anvil
open Spur

variable {n c a b f d : Nat} {V S A B Y : Type} {x y : Input n c V}
    (key : Census.Code B f) (hint : Census.Code A a)
    (p : Code n c V S A B) (r : File S)

def toll (n f a : Nat) (u : Report A B) :=
  f^u.choices.length * a^(min u.hints.length (n-2))

variable [Inhabited A]

variable (z : Nat)

def payload (x : Input n c V) (d : Nat) : Nat :=
  let g := (report x p r).hints
  if g.length ≤ z-2 then hint.pack g 0
  else ((hint.array _).rank ((((compile p r).output x).wire x).broadcast z d)).val

def message (x : Input n c V) (d : Nat) :=
  key.pack (report x p r).choices (payload hint p r z x d)

theorem affordable (x : Input n c V) (d : Nat) :
    message key hint p r z x d < toll z f a (report x p r) := by
  unfold message toll
  apply key.capacity
  unfold payload
  dsimp only
  split
  · next small =>
    rw [Nat.min_eq_left small]
    simpa only [Nat.mul_one] using hint.capacity (show 0 < 1 by decide) (report x p r).hints
  next large =>
    rw [Nat.min_eq_right (by omega)]
    exact Fin.isLt _

theorem unpack (same : message key hint p r z x d = message key hint p r z y d) :
    let q := compile p r
    q.output x = q.output y ∧
      ((q.output x).wire x).broadcast z d = ((q.output y).wire y).broadcast z d := by
  let s : Terms n c V S A := Expr.lit ∘ r
  have eq := sync (i := 0) key p (s := s) (x := x) (y := y)
    (r := r) (t := r) (fun _ => rfl) (fun _ => rfl)
    (l := payload hint p r z x d) (h := payload hint p r z y d) same
  refine ⟨eq.output,?_⟩
  have tail := eq.payload
  simp only [payload,eq.length] at tail
  split at tail
  · have tips := hint.unique eq.length tail
    exact congrArg (fun tree => tree.broadcast z d) (eq.aligned (fun _ => rfl) tips)
  have decoded := congrArg (hint.array (z-2)).read (Fin.ext tail)
  simpa only [Census.Code.left] using decoded

include key hint in
theorem occupied {X : Type} {l m : Nat}
    (source : Census.Code X l) (data : Census.Code V b) (answer : S → Y)
    {target : Input n c V → Y} (useful : Puncture.Recovers target)
    (read : X → Input n c V) (unique : ∀ i j, read i = read j → i = j)
    (correct : ∀ i, answer (run (read i) p r).value = target (read i))
    (cheap : ∀ i, toll n f a (report (read i) p r) ≤ m ∧
      ∃ k u, (compile p r).Deficit (read i) d k u) :
    l * b^c ≤ (b^n)^c*m := by
  let rows := fun x => Classical.choose (Classical.choose_spec (cheap x).2)
  let note := fun i => (⟨message key hint p r n (read i) d,
    Nat.lt_of_lt_of_le (affordable key hint p r n (read i) d) (cheap i).1⟩ : Fin m)
  refine Program.volume source data (Census.Code.index _) (q := compile p r) (d := d)
    answer useful read unique ?_ rows ?_ note ?_
  · intro i; rw [Anvil.correct,correct]
  · exact fun i => ⟨_,Classical.choose_spec (Classical.choose_spec (cheap i).2)⟩
  intro i j eq
  exact unpack key hint p r n (congrArg Fin.val eq)

include key hint in
/-- A hard input forces a long description on its own path, not
    the largest control cost times the largest data cost. -/
theorem isolate (data : Census.Code V b) (pos : 0 < b) (answer : S → Y)
    (useful : Puncture.Recovers (fun x => answer (run x p r).value)) :
    ∃ x, ∀ d k u, (compile p r).Deficit x d k u → b^c ≤ toll n f a (report x p r) := by
  apply Classical.byContradiction
  intro no
  have small (x) : toll n f a (report x p r) < b^c :=
    Nat.lt_of_not_ge fun high => no ⟨x,fun _ _ _ _ => high⟩
  have each (x) : ∃ d k u, (compile p r).Deficit x d k u := by
    apply Classical.byContradiction
    exact fun h => no ⟨x,fun d k u yes => False.elim (h ⟨d,k,u,yes⟩)⟩
  obtain ⟨deadline,cap⟩ := ((data.array n).array c).dominates (fun x => Classical.choose (each x))
  refine Nat.not_le_of_gt (Nat.sub_lt (Nat.pow_pos pos) (by decide))
    (Nat.le_of_mul_le_mul_left
      (occupied (d := deadline) key hint p r ((data.array n).array c) data answer useful id
        (fun _ _ h => h) (fun _ => rfl) (fun x => ⟨Nat.le_sub_one_of_lt (small x),?_⟩))
      (Nat.pow_pos (Nat.pow_pos pos)))
  obtain ⟨k,u,h⟩ := Classical.choose_spec (each x)
  exact ⟨k,u,h.pad (cap x) (Nat.le_refl _)⟩

end Accelerando.AArch64.Anvil
