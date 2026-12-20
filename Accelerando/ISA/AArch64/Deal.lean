import Accelerando.ISA.AArch64.Reel

namespace Accelerando.AArch64.Anvil
open Spur

abbrev Strip (n : Nat) := List (Fin n)
abbrev Deck (n c : Nat) (V S A : Type) := Terms n c V S A (Strip n)

variable {n c : Nat} {V S A B : Type}

def face (n c : Nat) : Replies n c (Strip n) := fun rows _ => rows

def Read.draw (g : Read n c V S) (s : Deck n c V S A) (blank : S) (k : Nat) :=
  putPair g.dst (fun b =>
    let rows := g.kind.page n k b
    Expr.read rows (.lit blank) (.lit blank) (fun _ _ _ => rows) (g.take b)) s

/-- A second expression program, constructed without knowing the
    dynamic choice of addresses, prices or replies. -/
def deal (blank : S) : Code n c V S A B → Nat → Deck n c V S A →
    Program n c V S (Strip n) A B
  | .load r next,k,s => deal blank next (r.kind.next k) (r.draw s blank k)
  | .op g next,k,s => deal blank next k (g.assign s)
  | .fuse g next,k,s => deal blank next k (g.assign s)
  | .test reg other pick next,k,s => .fork (s reg) (s other) pick (fun b => deal blank (next b) k s)
  | .ret reg,_,s => .emit (s reg)

def stream (p : Code n c V S A B) (r : File S) :=
  deal (r 0) p 0 (Expr.lit ∘ r)

def ofForm : Block.Form → Option Load
  | .single => some .single
  | .pair => some .pair
  | .wide => some .wide
  | _ => none

def loads : Nat → List (Event n c) → List (Nat × Load)
  | _,[] => []
  | i,e::es =>
    let tail := loads (i+1) es
    match ofForm e.form with
    | some l => (i,l)::tail
    | none => tail

theorem loads.read (g : Read n c V S) (r : File S) (es : List (Event n c)) (i : Nat) :
    loads i (g.event r::es) = (i,g.kind)::loads (i+1) es := by
  cases eq : g.kind <;> simp [loads,Read.event,eq,Load.form,ofForm]

theorem loads.op (g : Gate S A) (es : List (Event n c)) (i : Nat) :
    loads i (g.event n c::es) = loads (i+1) es := by
  cases eq : g.vector <;> simp [loads,Gate.event,eq,ofForm]

end Accelerando.AArch64.Anvil
