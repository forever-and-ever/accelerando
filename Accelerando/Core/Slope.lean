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

/-- One additive allowance for every batch length. The witness may
    optimize its schedule for n but must face all rivals at that n. -/
def Sustains (w r : Nat → Nat → Prop) (a b : Nat) :=
  ∃ k, ∀ n, ∃ t, w n t ∧ ∀ d, r n d → a*t ≤ b*d+k

namespace Sustains
variable {w r : Nat → Nat → Prop} {a b : Nat}

/-- The exact obstruction is unbounded cumulative price deficit,
    not a difference of peak rates. Both quotes may have bounded
    one-sided errors. No limit of average prices is required. -/
theorem prices {x y : Nat → Nat} {i j p q : Nat}
    (offer : ∀ n, ∃ t, w n t ∧ t ≤ x n+i)
    (due : ∀ {n t}, w n t → x n ≤ t+j)
    (counter : ∀ n, ∃ d, r n d ∧ d ≤ y n+p)
    (floor : ∀ {n d}, r n d → y n ≤ d+q) :
    Sustains w r a b ↔ ∃ k, ∀ n, a*x n ≤ b*y n+k := by
  constructor
  · rintro ⟨k,win⟩
    refine ⟨a*j+b*p+k,fun n => ?_⟩
    obtain ⟨t,ok,h⟩ := win n
    obtain ⟨d,rival,le⟩ := counter n
    have l := Nat.mul_le_mul_left a (due ok)
    have u := Nat.mul_le_mul_left b le
    rw [Nat.mul_add] at l u
    have := h d rival
    omega
  rintro ⟨k,room⟩
  refine ⟨a*i+b*q+k,fun n => ?_⟩
  obtain ⟨t,ok,le⟩ := offer n
  refine ⟨t,ok,fun d rival => ?_⟩
  have l := Nat.mul_le_mul_left b (floor rival)
  have u := Nat.mul_le_mul_left a le
  rw [Nat.mul_add] at l u
  have := room n
  omega

/-- The additive allowance cannot conceal a persistent price
    advantage, however small. -/
theorem linear {x y : Nat} :
    (∃ k, ∀ n : Nat, n*x ≤ n*y+k) ↔ x ≤ y := by
  constructor
  · rintro ⟨k,h⟩
    apply Nat.le_of_not_gt
    intro lt
    have gap := Nat.mul_le_mul_left (k+1) lt
    rw [Nat.mul_succ] at gap
    have := h (k+1)
    omega
  exact fun le => ⟨0,fun n => Nat.mul_le_mul_left n le⟩

end Sustains
end Accelerando
