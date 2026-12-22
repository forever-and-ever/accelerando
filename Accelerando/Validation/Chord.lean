import Accelerando.Validation.Collision

namespace Accelerando.Validation

/-- Suppose two pure streams and their 1:3 mixture admit prices
    within p/q. Any convex predictor on this segment (including
    a maximum of arbitrarily many affine resource loads) must obey
    this inequality on measurements. Allow δ extra ticks on the
    mixture. All measured values and δ have the same unit. -/
theorem chord {p q a m b δ d x y z : Nat}
    (valid : 0 < d) (left : Fits p q x (a*d)) (mix : Fits p q y (m*d))
    (right : Fits p q z (b*d)) (convex : 4*y ≤ x+3*z+4*δ*d) :
    4*m*(q*q) ≤ (a+3*b)*(p*p)+4*δ*(p*q) := by
  have low := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left q mix.1)
  have mid := Nat.mul_le_mul_left (p*q) convex
  have l := Nat.mul_le_mul_left p left.2
  have r := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left p right.2)
  apply Nat.le_of_mul_le_mul_right _ valid
  simp only [Nat.mul_add,Nat.add_mul] at *
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at *
  omega

end Accelerando.Validation
