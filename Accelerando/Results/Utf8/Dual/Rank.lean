import Accelerando.Results.Utf8.Dual.Layout

namespace Accelerando.Utf8.Dual

def pairs (q : Nat) := (q-56)/2
def fork (q : Nat) := q-56-pairs q

/-- The predecessor of each stream must arrive before the first
    split read. The two streams can deliberately touch the same line. -/
def slot (q k : Nat) :=
  let z := fork q
  if k = 0 then 0
  else if k+1 < z then 2*k
  else if k < z then 1
  else if k < 2*z-2 then 2*(k-z)+3
  else k

def key (q j : Nat) :=
  if j = 0 then 0
  else if j = 1 then fork q-1
  else if j < 2*fork q-2 then
    if j%2 = 0 then j/2 else fork q+(j-3)/2
  else j

variable {q k i : Nat}

theorem count (big : 512 ≤ q) : depth (q*64) = pairs q := by unfold depth pairs; omega

theorem middle (big : 512 ≤ q) : seam (q*64) = fork q*64 := by
  unfold seam fork; rw [count big]; unfold pairs; omega

theorem split (big : 512 ≤ q) :
    228 ≤ pairs q ∧ pairs q ≤ fork q ∧ fork q ≤ pairs q+1 ∧
    pairs q+fork q+56 = q := by unfold fork pairs; omega

theorem rank (big : 512 ≤ q) (use : k < q) : slot q k < q ∧ key q (slot q k) = k := by
  have := split big
  unfold slot; dsimp only
  repeat' first | split
  all_goals unfold key; (repeat' split) <;> omega

theorem unrank (big : 512 ≤ q) (use : k < q) : key q k < q ∧ slot q (key q k) = k := by
  have := split big
  unfold key; (repeat' split)
  all_goals unfold slot; dsimp only; (repeat' split) <;> omega

theorem zero (q : Nat) : slot q 0 = 0 := by simp [slot]

theorem outside (big : 512 ≤ q) (late : q-57 ≤ k) : slot q k = k := by
  have := split big
  unfold slot; dsimp only; (repeat' split) <;> omega

def x (q i : Nat) (z : Pitch := .h28) := if i+z.lead < pairs q then i+z.lead+1 else q-56+2*(i+z.lead-pairs q)
def y (q i : Nat) (z : Pitch := .h28) := if i+z.lead < pairs q then fork q+i+z.lead else q-56+2*(i+z.lead-pairs q)+1

theorem locations (big : 512 ≤ q) (i : Nat) (z : Pitch := .h28) :
    ahead (q*64) i z = x q i z*64 ∧ next (q*64) i z = y q i z*64 := by
  simp only [ahead,next,lead,high,low,middle big,count big,x,y]
  split <;> omega

end Accelerando.Utf8.Dual
