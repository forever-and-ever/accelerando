import Accelerando.Models.V3.Shares

namespace Accelerando.V3.Anvil
open Mass Spur

variable {n k d t extra : Nat} {x : Table n} {p : Scalar.Port} {j : Fin 8}

namespace Table

theorem minimum (x : Table n) (p) : 4 ≤ x.reply p := by
  unfold reply Scalar.due
  cases Scalar.formAt x.path p.1 <;> simp [Scalar.delay]

theorem large (wide : x.form p.1 = .wide) : 8 ≤ x.reply p := by
  unfold reply Scalar.due
  rw [show Scalar.formAt x.path p.1 = .wide from wide,Scalar.delay]
  omega

theorem counted (x : Table n) (j p) : (x.visible j p).length ≤ 2 := by
  refine Nat.le_trans (x.size j p) ?_
  cases x.form p.1 <;> cases p.2 <;> decide

theorem alone (x : Table n) (j p) (small : x.form p.1 ≠ .wide) :
    (x.visible j p).length ≤ 1 := by
  refine Nat.le_trans (x.size j p) ?_
  generalize x.form p.1 = f at *
  cases f <;> cases p.2 <;> first | decide | contradiction

theorem packet_le {w : Weight n} {b : Nat} (cap : (x.visible j p).length ≤ k)
    (paid : ∀ i ∈ x.visible j p, w i ≤ b) :
    packet w (x.visible j) p ≤ k*b := by
  have eq : Cone.view (x.visible j) [p] = (· ∈ x.visible j p) := by
    funext; simp [Cone.view]
  rw [packet,eq]
  exact Nat.le_trans (list_bound (x.visible j p) (fun _ i => i) paid) (Nat.mul_le_mul_right _ cap)

theorem alone_le {w : Weight n} {b : Nat} (small : x.form p.1 ≠ .wide)
    (paid : ∀ i ∈ x.visible j p, w i ≤ b) : packet w (x.visible j) p ≤ b := by
  simpa only [Nat.one_mul] using packet_le (x.alone j p small) paid

/-- Delay the origin by t. Subsequent prices double until the
    fourth wave where the increment can be clipped. -/
def ladder (x : Table n) (j : Fin 8) (t extra : Nat) : Weight n := fun i =>
  2^(4+t) + (2^(4+t) * missing (x.first j 1) i +
    (2^(5+t) * missing (x.first j 2) i + extra * missing (x.first j 3) i))

theorem volume (h : Issued x d k) (j t extra) :
    n*2^(4+t) + (2^(4+t)*(n-(k-x.early.length)) +
     (2^(5+t)*(n-(2*k-x.early.length)) + extra*(n-(3*k-x.early.length)))) ≤
    total (x.ladder j t extra) := by
  have one := h.bound j (ticks := 1) (by decide)
  have two := h.bound j (ticks := 2) (by decide)
  have three := h.bound j (ticks := 3) (by decide)
  unfold ladder
  rw [add,const,add,add,scale,scale,scale]
  exact Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.le_trans (by omega) (missing_bound _))) (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.le_trans (by omega) (missing_bound _)))
    (Nat.mul_le_mul_left _ (Nat.le_trans (by omega) (missing_bound _)))))

theorem ceiling (x : Table n) (j t extra i) :
    x.ladder j t extra i ≤ 2^(6+t)+extra := by
  rw [ladder,show 6+t = (4+t)+2 by omega,show 5+t = (4+t)+1 by omega,Nat.pow_add 2 (4+t) 2,
    Nat.pow_add 2 (4+t) 1]
  unfold missing
  repeat' first | omega | split

theorem price (h : Issued x d k) {i : Fin n} (hit : i ∈ x.visible j p)
    (cap : extra ≤ 2^(6+t)) : x.ladder j t extra i ≤ 2^(x.reply p+t) := by
  have start := x.minimum p
  by_cases late : 7 ≤ x.reply p
  · refine Nat.le_trans (x.ceiling _ _ _ _) ?_
    have := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 6+t+1 ≤ x.reply p+t by omega)
    rw [Nat.pow_succ] at this; omega
  have last := first_wave (ticks := 3) h (by decide) (p := p) (by omega) hit
  by_cases after : 6 = x.reply p
  · simp only [ladder,missing,if_pos last,← after]
    rw [show 6+t = (4+t)+2 by omega,show 5+t = (4+t)+1 by omega,
      Nat.pow_add 2 (4+t) 2,Nat.pow_add 2 (4+t) 1]
    repeat' first | omega | split
  have mid := first_wave (ticks := 2) h (by decide) (p := p) (by omega) hit
  by_cases first : x.reply p = 4
  · simp [ladder,missing,last,mid,first,first_wave (ticks := 1) h (by decide) (p := p) (by omega) hit]
  simp only [ladder,missing,if_pos last,if_pos mid,show x.reply p = 5 by omega]
  rw [show 5+t = (4+t)+1 by omega,Nat.pow_succ]
  split <;> omega

end Table
end Accelerando.V3.Anvil
