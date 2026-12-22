import Accelerando.Core.Robust

/- Append one data declaration and two kernel-checked cutoffs per
   competitor. The caller supplies times, not a sorting oracle. -/
namespace Accelerando.Arrow

set_option maxHeartbeats 800000

structure Timings where
  first : Nat
  second : Nat
  a : List Nat
  b : List Nat

def central (m : Nat) (xs : List Nat) :=
  xs.length == 15 && 8 ≤ xs.countP (· ≤ m) && 8 ≤ xs.countP (m ≤ ·)

def Timings.upper (t : Timings) := max t.first t.second
def Timings.lower (t : Timings) := min t.first t.second

structure Row where
  index : Nat
  calls : Nat
  ours : Timings
  rival : Timings

def Row.cost (scale : Nat) (r : Row) := r.ours.upper * (scale/r.calls)
def Row.price (scale : Nat) (r : Row) := r.rival.lower * (scale/r.calls)

def Timings.full (t : Timings) :=
  central t.first t.a && central t.second t.b

def Row.full (scale : Nat) (r : Row) :=
  0 < r.calls && scale % r.calls == 0 && r.ours.full && r.rival.full

def valid (s : Nat) (xs : List Row) :=
  0 < s && xs.map Row.index == List.range 26 && xs.all (Row.full s)

def spread (s : Nat) (xs : List Row) (p q : Nat) :=
  (demand (Robust.loss (Row.cost s) (Row.price s) p q) xs,
   demand (Robust.gain (Row.cost s) (Row.price s) p q) xs)

theorem limit {xs : List Row} {s p q l g : Nat}
    (bills : spread s xs p q = (l,g))
    {lo hi : Nat} (order : lo ≤ hi) (pos : 0 < hi) :
    Robust xs (Row.cost s) (Row.price s) p q lo hi ↔ hi*l ≤ lo*g := by
  rw [Robust.exact _ _ _ _ _ order pos,(Prod.mk.inj bills).1,(Prod.mk.inj bills).2]

end Accelerando.Arrow
