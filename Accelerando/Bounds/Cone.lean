import Accelerando.Bounds.Puncture

namespace Accelerando.Cone
open Census

/-- A port is a reply of the observation machine, not a reservation
    pipe. A join can consult a small extra channel with any support. -/
inductive Tree (P A : Type) where
  | fixed
  | tap (port : P) (steer : List P)
  | join (left right : Tree P A) (hint : A) (support : List P)
  deriving Repr

def Note (A : Type) : Nat → Type
  | 0 => Fin 1
  | k+1 => A × Note A k × Note A k

def alphabet (a : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => a * (alphabet a k * alphabet a k)

variable {P A : Type} {a : Nat}

def code (letter : Code A a) : (k : Nat) → Code (Note A k) (alphabet a k)
  | 0 => .index 1
  | k+1 => letter.pair ((code letter k).pair (code letter k))

namespace Tree
variable {tree other : Tree P A} {k cut : Nat} {due : P → Nat}

def quiet [Inhabited A] : (k : Nat) → Note A k
  | 0 => (0 : Fin 1)
  | k+1 => (default,quiet k,quiet k)

/-- Padding makes the size of the message independent of the path. -/
def note [Inhabited A] (tree : Tree P A) : (k : Nat) → Note A k
  | 0 => (0 : Fin 1)
  | k+1 => match tree with
    | .join l r h _ => (h,l.note k,r.note k)
    | _ => quiet (k+1)

def changed (moved : P → Prop) (ps : List P) := ∃ p ∈ ps, moved p

/-- A local disagreement. If a change comes through a hint, some
    observed cell supplying that hint must have changed as well. -/
def Rift (moved : P → Prop) : Tree P A → Tree P A → Prop
  | .fixed,_ => False
  | .tap p prev,_ => moved p ∨ changed moved prev
  | .join l r h ps,.join u v g _ =>
    (h ≠ g ∧ changed moved ps) ∨ l.Rift moved u ∨ r.Rift moved v
  | .join ..,_ => False

def Ready (due : P → Nat) (d : Nat) : Tree P A → Prop
  | .fixed => True
  | .tap p prev => due p ≤ d ∧ ∀ q ∈ prev, due q + 4 ≤ d
  | .join l r _ ps => ∃ t < d, l.Ready due t ∧ r.Ready due t ∧
    ∀ q ∈ ps, due q ≤ t

theorem Ready.weaken {d e : Nat} (h : tree.Ready due d) (le : d ≤ e) : tree.Ready due e := by
  cases tree with
  | fixed => trivial
  | tap _ _ => exact ⟨Nat.le_trans h.1 le,fun q hq => Nat.le_trans (h.2 _ hq) le⟩
  | join _ _ _ _ =>
    obtain ⟨t,lt,rest⟩ := h
    exact ⟨t,Nat.lt_of_lt_of_le lt le,rest⟩

/-- This lemma is also the base case at the far side of a cut:
    a changed wire always has a causal observation. -/
theorem cause {moved : P → Prop} {d : Nat}
    (early : tree.Ready due d) (h : tree.Rift moved other) :
    ∃ p, moved p ∧ due p ≤ d := by
  induction tree generalizing other d with
  | fixed => contradiction
  | tap p ps =>
    rcases h with here | ⟨q,hq,there⟩
    · exact ⟨_,here,early.1⟩
    have := early.2 q hq
    exact ⟨_,there,by omega⟩
  | join l r _ ps left right =>
    obtain ⟨t,lt,e,f,g⟩ := early
    cases other with
    | join u v _ _ =>
      rcases h with ⟨_,p,hp,h⟩ | a | b
      · exact ⟨_,h,Nat.le_trans (g p hp) (Nat.le_of_lt lt)⟩
      · exact left (e.weaken (Nat.le_of_lt lt)) a
      exact right (f.weaken (Nat.le_of_lt lt)) b
    | _ => contradiction

end Tree
end Accelerando.Cone
