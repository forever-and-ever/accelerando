import Std

namespace Accelerando.Spur

abbrev Input (n c : Nat) (V : Type) := Fin c → Fin n → V
abbrev Window (n c : Nat) := Fin c → List (Fin n)
abbrev Replies (n c : Nat) (P : Type) := P → Window n c

/-- Registers in single-assignment form, unfolded at each use.
    V: a digit. S: an intermediate value. P: a named reply. A: a hint. -/
inductive Expr (n c : Nat) (V S P A : Type) where
  | lit (value : S)
  | read (port : P) (base index : Expr n c V S P A)
      (select : S → S → Window n c) (take : S → S → (Fin c → List V) → S)
  | gate (left right aux guard : Expr n c V S P A) (hint : S → S → A) (f : S → S → A → S)

inductive Program (n c : Nat) (V S P A B : Type) where
  | emit (answer : Expr n c V S P A)
  | fork (test other : Expr n c V S P A) (choose : S → S → B) (next : B → Program n c V S P A B)

variable {n c : Nat} {V S P A B : Type}

namespace Expr

def cells (x : Input n c V) (w : Window n c) := fun j => (w j).map (x j)

def eval (x : Input n c V) : Expr n c V S P A → S
  | .lit v => v
  | .read _ a b pick take =>
    let u := a.eval x; let v := b.eval x
    take u v (cells x (pick u v))
  | .gate l r aux g h f => f (l.eval x) (r.eval x) (h (aux.eval x) (g.eval x))

def live : Expr n c V S P A → Bool
  | .lit _ => false
  | .read .. => true
  | .gate l r aux g .. => l.live || r.live || aux.live || g.live

theorem fixed (x y : Input n c V) (e : Expr n c V S P A) (quiet : e.live = false) :
    e.eval x = e.eval y := by
  induction e with
  | lit => rfl
  | read => contradiction
  | gate l r aux g h f left right side fourth =>
    simp only [live,Bool.or_eq_false_iff] at quiet
    rw [eval,eval,left quiet.1.1.1,right quiet.1.1.2,side quiet.1.2,fourth quiet.2]

/-- Multiple uses of a reply at one input must agree on what was fetched. -/
def served (x : Input n c V) (rows : Replies n c P) : Expr n c V S P A → Prop
  | .lit _ => True
  | .read p a b pick _ =>
    rows p = pick (a.eval x) (b.eval x) ∧ a.served x rows ∧ b.served x rows
  | .gate l r aux g .. => l.served x rows ∧ r.served x rows ∧ aux.served x rows ∧ g.served x rows

end Expr

namespace Program

def output (x : Input n c V) : Program n c V S P A B → Expr n c V S P A
  | .emit e => e
  | .fork t u f next => (next (f (t.eval x) (u.eval x))).output x

def run (x : Input n c V) (q : Program n c V S P A B) := (q.output x).eval x

def served (x : Input n c V) (rows : Replies n c P) : Program n c V S P A B → Prop
  | .emit e => e.served x rows
  | .fork t u f next => t.served x rows ∧ u.served x rows ∧ (next (f (t.eval x) (u.eval x))).served x rows

theorem reads {x : Input n c V} {rows : Replies n c P} {q : Program n c V S P A B}
    (h : q.served x rows) : (q.output x).served x rows := by
  induction q with
  | emit => exact h
  | fork _ _ _ _ ih => exact ih _ h.2.2

end Program
end Accelerando.Spur
