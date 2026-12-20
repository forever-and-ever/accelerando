import Accelerando.Bounds.Census

namespace Accelerando.Census.Code

variable {X : Type} {n : Nat} (a : Code X n)

def prepend (x : X) (tail : Nat) := (a.rank x).val + n*tail

theorem split {x y : X} {u v : Nat} (same : a.prepend x u = a.prepend y v) :
    x = y ∧ u = v := by
  have pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (a.rank x).isLt
  have low := congrArg (· % n) same
  have high := congrArg (· / n) same
  simp only [prepend,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (a.rank x).isLt,
    Nat.mod_eq_of_lt (a.rank y).isLt] at low
  simp only [prepend,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (a.rank x).isLt,
    Nat.div_eq_of_lt (a.rank y).isLt,Nat.zero_add] at high
  exact ⟨by simpa only [left] using congrArg a.read (Fin.ext low),high⟩

/-- Write a string in front of an arbitrary integer payload.
    End of string must be recognizable from the prefix. -/
def pack (xs : List X) (tail : Nat) := xs.foldr a.prepend tail

theorem capacity {tail bound : Nat} (fits : tail < bound) (xs : List X) :
    a.pack xs tail < n^xs.length * bound := by
  induction xs with
  | nil => simpa [pack] using fits
  | cons x xs ih =>
    have large := Nat.mul_le_mul_left n ih
    rw [Nat.mul_succ,← Nat.mul_assoc,← Nat.pow_succ'] at large
    have rank := (a.rank x).isLt
    change a.prepend x (a.pack xs tail) < n^xs.length.succ * bound
    unfold prepend
    omega

theorem unique {xs ys : List X} (len : xs.length = ys.length)
    (eq : a.pack xs 0 = a.pack ys 0) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨rfl,tail⟩ := a.split (x := x) (y := y) (u := a.pack xs 0) (v := a.pack ys 0) eq
      rw [ih (Nat.succ.inj len) tail]

end Accelerando.Census.Code
