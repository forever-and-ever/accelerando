import Accelerando.ISA.AArch64.Lower
import Accelerando.Bounds.Channel

namespace Accelerando.AArch64.Anvil
open Spur

/-- Names needed to describe an arbitrary computed value chosen
    after a prefix. Repeated uses of a register create new names. -/
structure Book (E B : Type) where
  loads : List Nat := []
  gates : List E := []
  choices : List B := []

namespace Book
variable {E B : Type}

def load (i : Nat) (b : Book E B) := {b with loads := i :: b.loads}
def gate (e : E) (b : Book E B) := {b with gates := e :: b.gates}
def fork (v : B) (b : Book E B) := {b with choices := v :: b.choices}

def size (b : Book E B) := b.loads.length + b.gates.length + b.choices.length

end Book

variable {n c : Nat} {V S A B : Type}
    {x y : Input n c V} {p : Code n c V S A B} {s : Terms n c V S A}

def skim (limit : Nat) (x : Input n c V) :
    Code n c V S A B → Nat → Terms n c V S A → Book (Expr n c V S Ports A) B
  | .ret _,_,_ => {}
  | .load g next,i,s =>
    if i < limit then Book.load i (skim limit x next (i+1) (g.assign i s)) else {}
  | .op g next,i,s =>
    if i < limit then Book.gate ((g.assign s) g.dst) (skim limit x next (i+1) (g.assign s))
    else {}
  | .fuse g next,i,s =>
    if i < limit then Book.gate ((g.assign s) g.dst) (skim limit x next (i+1) (g.assign s))
    else {}
  | .test a b pick next,i,s =>
    let key := pick ((s a).eval x) ((s b).eval x)
    if i < limit then Book.fork key (skim limit x (next key) (i+1) s) else {}

variable {i limit f z w : Nat}

theorem closed (late : limit ≤ i) : skim limit x p i s = {} := by
  cases p <;> simp [skim,Nat.not_lt_of_ge late]

theorem within (p : Code n c V S A B) (limit i : Nat) (s : Terms n c V S A) (x : Input n c V) :
    (skim limit x p i s).size ≤ limit-i := by
  induction p generalizing i s with
  | ret => exact Nat.zero_le _
  | load g next ih =>
    have rem := ih (i+1) (g.assign i s)
    rw [skim]
    split
    · simp only [Book.size,Book.load,List.length_cons] at rem ⊢; omega
    exact Nat.zero_le _
  | op g next ih | fuse g next ih =>
    have rem := ih (i+1) (g.assign s)
    rw [skim]
    split
    · simp only [Book.size,Book.gate,List.length_cons] at rem ⊢; omega
    exact Nat.zero_le _
  | test a b pick next ih =>
    have rem := ih (pick ((s a).eval x) ((s b).eval x)) (i+1) s
    rw [skim]
    split
    · simp only [Book.size,Book.fork,List.length_cons] at rem ⊢; omega
    exact Nat.zero_le _

theorem recognized (key : Census.Code B f)
    (eq : key.pack (skim limit x p i s).choices z = key.pack (skim limit y p i s).choices w) :
    skim limit x p i s = skim limit y p i s ∧ z = w := by
  induction p generalizing i s with
  | ret => exact ⟨rfl,eq⟩
  | load g next ih =>
    by_cases old : limit ≤ i
    · rw [closed old,closed old] at eq ⊢; exact ⟨rfl,eq⟩
    simp only [skim,if_pos (Nat.lt_of_not_ge old),Book.load] at eq ⊢
    obtain ⟨same,tail⟩ := ih eq
    rw [same]
    exact ⟨rfl,tail⟩
  | op g next ih | fuse g next ih =>
    by_cases old : limit ≤ i
    · rw [closed old,closed old] at eq ⊢; exact ⟨rfl,eq⟩
    simp only [skim,if_pos (Nat.lt_of_not_ge old),Book.gate] at eq ⊢
    obtain ⟨same,tail⟩ := ih eq
    rw [same]
    exact ⟨rfl,tail⟩
  | test a b pick next ih =>
    by_cases old : limit ≤ i
    · rw [closed old,closed old] at eq ⊢; exact ⟨rfl,eq⟩
    let l := pick ((s a).eval x) ((s b).eval x)
    let r := pick ((s a).eval y) ((s b).eval y)
    simp only [skim,if_pos (Nat.lt_of_not_ge old),Book.fork] at eq ⊢
    obtain ⟨same,tail⟩ := key.split (x := l) (y := r)
      (u := key.pack (skim limit x (next l) (i+1) s).choices z)
      (v := key.pack (skim limit y (next r) (i+1) s).choices w) eq
    dsimp only [l,r] at same tail
    rw [← same] at tail ⊢
    obtain ⟨done,last⟩ := ih _ tail
    rw [done]
    exact ⟨rfl,last⟩

end Accelerando.AArch64.Anvil
