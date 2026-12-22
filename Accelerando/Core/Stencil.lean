import Std

namespace Accelerando.Stencil

abbrev Past (α : Type) := Nat → α
variable {α : Type}

def push (h : Past α) (x : α) : Past α
  | 0 => x
  | i+1 => h i

def after (h : Past α) (xs : List α) := xs.foldl push h

def Pass (test : Past α → α → Prop) (h : Past α) : List α → Prop
  | [] => True
  | x :: xs => test h x ∧ Pass test (push h x) xs

def Accepts (test : Past α → α → Prop) (done : Past α → Prop) (h : Past α) (xs : List α) :=
  Pass test h xs ∧ done (after h xs)

instance passDecidable (test : Past α → α → Prop) [∀ h, DecidablePred (test h)]
    (h : Past α) (xs : List α) : Decidable (Pass test h xs) :=
  match xs with
  | [] => isTrue trivial
  | x :: xs =>
    letI := passDecidable test (push h x) xs
    inferInstanceAs (Decidable (test h x ∧ Pass test (push h x) xs))

variable {test : Past α → α → Prop} {done : Past α → Prop} {h : Past α}
  {xs ys : List α} {x : α}

theorem cons : Accepts test done h (x::xs) ↔ test h x ∧ Accepts test done (push h x) xs :=
  and_assoc

theorem nil : Accepts test done h [] ↔ done h := and_iff_right trivial

theorem after_append : after h (xs ++ ys) = after (after h xs) ys := List.foldl_append

theorem split : Pass test h (xs ++ ys) ↔ Pass test h xs ∧ Pass test (after h xs) ys := by
  induction xs generalizing h with
  | nil => exact (and_iff_right trivial).symm
  | cons x xs ih => rw [List.cons_append,Pass,ih,← and_assoc]; rfl

theorem join : Accepts test done h (xs ++ ys) ↔
    Pass test h xs ∧ Accepts test done (after h xs) ys := by
  unfold Accepts
  rw [split,after_append,and_assoc]

/-- Use one parallel lane per position. A lane sees its left neighbours
    from the same batch, then from the preceding history. -/
def lane (h : Past α) (v : Nat → α) (i : Nat) : Past α :=
  fun j => if j < i then v (i-1-j) else h (j-i)

def block (n : Nat) (v : Nat → α) := List.ofFn (n := n) fun i => v i

theorem snoc (n : Nat) (v : Nat → α) : block (n+1) v = block n v ++ [v n] := by
  unfold block; rw [List.ofFn_add]; rfl

theorem advance (h : Past α) (v : Nat → α) (n : Nat) :
    after h (block n v) = lane h v n := by
  induction n with
  | zero => funext j; simp [after,lane,block]
  | succ n ih =>
    rw [snoc,after_append,ih]
    funext j
    cases j with
    | zero => simp [after,push,lane]
    | succ j =>
      change lane h v n j = lane h v (n+1) (j+1)
      simp [lane,Nat.sub_sub,Nat.add_comm]

theorem parallel (v : Nat → α) (n : Nat) :
    Pass test h (block n v) ↔ ∀ i < n, test (lane h v i) (v i) := by
  induction n with
  | zero => simp [Pass,block]
  | succ n ih =>
    rw [snoc,split,ih,advance]
    simp only [Pass,and_true]
    exact Nat.forall_lt_succ_right.symm

end Accelerando.Stencil
