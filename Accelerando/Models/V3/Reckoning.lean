import Accelerando.Models.V3.Rotor

namespace Accelerando.V3.Rotor
open AArch64.Anvil

/-- Descend by remaining read capacity rather than instruction count.
    Insert shapes on the left to share partial masks. -/
def tests (floor : Nat) : Nat → List Load → Bool
  | 0,xs => decide (floor ≤ invoice xs)
  | 1,xs => decide (floor ≤ invoice (.single::xs))
  | n+2,xs => tests floor (n+1) (.single::xs) &&
              tests floor n (.pair::xs) && tests floor n (.wide::xs)

theorem covers {floor : Nat} (xs ys : List Load)
    (ok : tests floor (places xs) ys) : floor ≤ invoice (xs.reverse ++ ys) := by
  induction xs generalizing ys with
  | nil => exact of_decide_eq_true ok
  | cons l xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [show places (l::xs) = space l.form + places xs from rfl,Nat.add_comm] at ok
    apply ih
    cases l with
    | pair => exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    | wide => exact (Bool.and_eq_true_iff.mp ok).2
    | single =>
      change tests floor (places xs + 1) ys = true at ok
      cases eq : places xs with
      | zero => rw [eq] at ok; exact ok
      | succ k =>
        rw [eq] at ok
        exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem green : tests 1040 14 [] := by decide +kernel

theorem cut {xs : List Load} (full : places xs = 14) : 1040 ≤ invoice xs := by
  have size : places xs.reverse = 14 := by simpa [places,List.map_reverse] using full
  simpa using covers (floor := 1040) xs.reverse [] (by rw [size]; exact green)

end Accelerando.V3.Rotor
