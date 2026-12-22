import Accelerando.Core.Margin

namespace Accelerando

/-- Witness spend and rival credit, in a common unit smaller than
    a tick. The prices behind the two numbers need not coincide. -/
structure Invoice (unit t d spend credit : Nat) : Prop where
  upper : t*unit ≤ spend
  lower : credit ≤ d*unit

namespace Invoice
variable {I : Type} {unit t d spend credit : Nat}

theorem weighted (xs : List I) (mass : I → Nat) {t d spend credit : I → Nat}
    (h : ∀ i ∈ xs, Invoice unit (t i) (d i) (spend i) (credit i)) :
    Invoice unit (total xs mass t) (total xs mass d)
      (total xs mass spend) (total xs mass credit) := by
  constructor
  · rw [Nat.mul_comm,← total_mul]
    exact demand_mono fun i hi => Nat.mul_le_mul_left _ (by dsimp only; rw [Nat.mul_comm]; exact (h i hi).upper)
  rw [Nat.mul_comm,← total_mul]
  exact demand_mono fun i hi => Nat.mul_le_mul_left _ (by dsimp only; rw [Nat.mul_comm]; exact (h i hi).lower)

theorem compete (h : Invoice unit t d spend credit) (pos : 0 < unit) {a b : Nat}
    (room : a*spend ≤ b*credit) : a*t ≤ b*d := by
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ h.upper) (Nat.le_trans room (Nat.mul_le_mul_left _ h.lower))

/-- A service spread a:b and a fixed drain D per row. Only the
    aggregate priced volume has to clear the margin. -/
theorem market (xs : List I) (mass : I → Nat) {t d W V P R : I → Nat}
    {D a b k l : Nat} (pos : 0 < unit) (scale : 0 < a)
    (h : ∀ i ∈ xs, Invoice unit (t i) (d i) ((W i+D)*P i) (V i*R i))
    (price : ∀ i ∈ xs, a*P i ≤ b*R i)
    (room : k*b*(total xs mass (fun i => W i*R i) + D*total xs mass R) ≤
      l*a*total xs mass (fun i => V i*R i)) :
    k*total xs mass t ≤ l*total xs mass d := by
  have compare : a*total xs mass (fun i => (W i+D)*P i) ≤ b*total xs mass (fun i => (W i+D)*R i) := by
    rw [← total_mul,← total_mul]
    exact demand_mono fun i hi => Nat.mul_le_mul_left _ (by
      dsimp only; rw [Nat.mul_left_comm,Nat.mul_left_comm b]
      exact Nat.mul_le_mul_left _ (price i hi))
  have cost : total xs mass (fun i => (W i+D)*R i) =
      total xs mass (fun i => W i*R i) + D*total xs mass R := by
    simp only [Nat.add_mul,total_add,total_mul]
  rw [cost] at compare
  apply (weighted xs mass h).compete pos
  apply Nat.le_of_mul_le_mul_left _ scale
  rw [Nat.mul_left_comm a k,Nat.mul_left_comm a l]
  exact Nat.le_trans (Nat.mul_le_mul_left k compare)
    (by rw [← Nat.mul_assoc,← Nat.mul_assoc]; exact room)

/-- Allocate a 10% margin across fixed charges, free rejections
    and a rival's cheaper service. Only the weighted totals bind. -/
theorem headroom (xs : List I) (mass : I → Nat) {t d x y z f : I → Nat}
    (pos : 0 < unit)
    (h : ∀ i ∈ xs, Invoice unit (t i) (d i) (x i+f i) (z i))
    (size : 40*total xs mass f ≤ total xs mass x)
    (clean : 49*total xs mass x ≤ 50*total xs mass y)
    (price : 20*total xs mass y ≤ 21*total xs mass z) :
    10*total xs mass t ≤ 11*total xs mass d := by
  apply (weighted xs mass h).compete pos
  rw [total_add]
  omega

end Invoice
end Accelerando
