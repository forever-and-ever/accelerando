import Std

namespace Accelerando

/-- A finite certificate for exact sustained interval work/rate.
    The launch count, time unit and completion event are shared.
    The rival relation may be a much larger relaxation. -/
structure Slope (witness rival : Nat → Nat → Prop) (work rate fill burst : Nat) : Prop where
  positive : 0 < rate
  attain : ∀ n, ∃ d, witness n d ∧ d * rate ≤ n * work + fill
  included : ∀ {n d}, witness n d → rival n d
  lower : ∀ {n d}, rival n d → n * work ≤ d * rate + burst

namespace Slope
variable {witness rival : Nat → Nat → Prop} {work rate fill burst : Nat}
    (h : Slope witness rival work rate fill burst)

include h

/-- Even a subsequence of arbitrarily large winning batches is
    impossible. The challenger can pick its own additive constant. -/
theorem excludes (p q k : Nat)
    (faster : ∀ threshold, ∃ n d, threshold ≤ n ∧ rival n d ∧ d*q ≤ n*p + k) :
    work*q ≤ rate*p := by
  obtain ⟨n,d,big,paid,upper⟩ := faster (burst*q + k*rate + 1)
  have b := Nat.mul_le_mul_right q (h.lower paid)
  have a := Nat.mul_le_mul_right rate upper
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm rate q] at b
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm p rate] at a
  apply Nat.le_of_not_gt
  intro cheaper
  have gap := Nat.mul_le_mul_left n cheaper
  rw [Nat.mul_succ] at gap
  omega

theorem tight (n : Nat) :
    ∃ d, witness n d ∧ n*work ≤ d*rate + burst ∧ d*rate ≤ n*work + fill := by
  obtain ⟨d,ran,ends⟩ := h.attain n
  exact ⟨_,ran,h.lower (h.included ran),ends⟩

end Slope
end Accelerando
