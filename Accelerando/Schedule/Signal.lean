import Accelerando.Bounds.Fan
import Accelerando.Schedule.Flow

namespace Accelerando.Cone
variable {P A : Type}

def horizon (due : P → Nat) (lag : Nat) : List P → Nat
  | [] => 0
  | p::ps => max (due p+lag) (horizon due lag ps)

theorem inside {due : P → Nat} {lag d : Nat} {xs : List P}
    (bound : horizon due lag xs ≤ d) : ∀ q ∈ xs, due q+lag ≤ d := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    rw [horizon,Nat.max_le] at bound
    exact List.forall_mem_cons.mpr ⟨bound.1,ih bound.2⟩

def Tree.arrival (due : P → Nat) : Tree P A → Nat
  | .fixed => 0
  | .tap p other => max (due p) (horizon due 4 other)
  | .join l r _ aux => max (max (l.arrival due) (r.arrival due)) (horizon due 0 aux) + 1

theorem Tree.available {due : P → Nat} {d : Nat} {t : Tree P A}
    (ok : t.arrival due ≤ d) : t.Ready due d := by
  induction t generalizing d with
  | fixed => trivial
  | tap p ps =>
    rw [arrival,Nat.max_le] at ok
    exact ⟨ok.1,inside ok.2⟩
  | join l r _ ps left right =>
    rw [arrival] at ok
    let t := max (max (l.arrival due) (r.arrival due)) (horizon due 0 ps)
    have both := Nat.max_le.mp (Nat.le_refl t)
    have lr := Nat.max_le.mp both.1
    exact ⟨t,ok,left lr.1,right lr.2,inside both.2⟩

/-- The caller supplies the issue tick of each actual branch.
    Work backwards from the last return to the first decision. -/
def resolves (due : P → Nat) (branch : Nat → Option Nat) :
    Nat → List (Nat × Tree P A) → Bool
  | _,[] => true
  | endAt,(i,wire)::xs =>
    match branch i with
    | none => false
    | some t => t < endAt && wire.arrival due ≤ t && resolves due branch t xs

theorem resolves.limit {due : P → Nat} {branch : Nat → Option Nat}
    {finish : Nat} {choices : List (Nat × Tree P A)}
    (ok : resolves due branch finish choices) (j : Nat) (t : Tree P A)
    (mem : (choices.map Prod.snd)[j]? = some t) :
    t.arrival due + (j+1) ≤ finish := by
  induction choices generalizing finish j with
  | nil => simp at mem
  | cons entry rest ih =>
    obtain ⟨i,x⟩ := entry
    rw [resolves] at ok
    split at ok
    · contradiction
    next atTick =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      cases j with
      | zero =>
        simp at mem
        subst t
        omega
      | succ j =>
        have paid := ih ok.2 j mem
        omega

structure Script (P A : Type) where
  answer : Tree P A
  choices : List (Nat × Tree P A) := []
  exit : Nat
  deriving Repr

def Script.roots (s : Script P A) : Roots P A :=
  ⟨s.answer,s.choices.map Prod.snd⟩

def Script.check (s : Script P A) (due : P → Nat)
    (branch leave : Nat → Option Nat) (d : Nat) : Bool :=
  match leave s.exit with
  | none => false
  | some t => t < d && s.answer.arrival due ≤ d && resolves due branch t s.choices

theorem Script.valid {s : Script P A} {due : P → Nat} {branch leave : Nat → Option Nat}
    {d e : Nat} (ok : s.check due branch leave d) (bound : d ≤ e) :
    s.roots.Ready due e := by
  unfold check at ok
  split at ok
  · contradiction
  next ret =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    refine ⟨Tree.available (Nat.le_trans ok.1.2 bound),?_⟩
    intro j t mem
    have paid := resolves.limit ok.2 _ _ mem
    exact ⟨by omega,Tree.available (by omega)⟩

end Accelerando.Cone
