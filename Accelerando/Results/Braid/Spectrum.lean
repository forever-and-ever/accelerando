import Accelerando.Results.Braid.Atlas
import Accelerando.Bounds.Tent
import Accelerando.Validation.Fibre

namespace Accelerando.Braid
open Afterglow Grams Validation

variable {k K H p q B : Nat}

/-- Sharp at infinity, with only the cost of one recovery left over
    in the lower member of each finite pair. -/
theorem distort (small : K ≤ H) (n : Nat) (pos : 0 < n) :
    ∃ v w, localAt (3*K+2) v w ∧ price H v = n*(2*H+1) ∧
      price H w = n*(H+K+1)+(H-K) := by
  let xs := List.replicate n (H-K)
  have size : xs.length = n := List.length_replicate
  have high : ∀ r, min (n*(H-K)) (H-K) ≤ r → r ≤ n*(H-K) →
      ∃ w, localAt (3*K+2) (pad K xs) w ∧ price H w = n*(H+K+1)+r := by
    intro r lo hi
    have mass : demand id xs = n*(H-K) := by simp [xs,demand,List.sum_replicate_nat]
    obtain ⟨w,same,h⟩ := (atlas K (H-K) xs (by omega) r).mpr (by rw [mass,size];omega)
    have len := sameSize same
    rw [pad,(rows _).2.2,List.length_map,(Bands.lift K 0 _).2,size,mass] at len
    rw [Nat.add_sub_of_le small,size,← len] at h
    refine ⟨w,same,h.trans ?_⟩
    rw [show H+K+1 = 1+((K+(H-K))+K) by omega]
    simp only [Nat.mul_add,Nat.mul_one]
    omega
  obtain ⟨v,sv,c⟩ := high _ (Nat.min_le_left ..) (Nat.le_refl _)
  obtain ⟨w,sw,d⟩ := high _ (Nat.min_le_right ..) (Nat.le_mul_of_pos_left _ pos)
  rw [← Nat.mul_add,show H+K+1+(H-K) = 2*H+1 by omega] at c
  exact ⟨v,w,(relation _).trans ((relation _).symm sv) sw,c,d⟩

theorem necessary (good : Predictable (localAt k) (price H) p q B) (one : q ≤ p) :
    (2*H+1)*(q*q) ≤ (H+k/3+1)*(p*p) := by
  by_cases full : H ≤ k/3
  · exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul one one)
  let C := (H-k/3)*(p*p)+B*(p+q)
  obtain ⟨v,w,same,top,low⟩ := distort (H:=H) (K:=k/3) (by omega) (C+1) (Nat.succ_pos _)
  have key : localAt k v w := fun j lj => same j (by omega)
  have a := Nat.mul_le_mul_right (q*q) (Nat.le_of_eq top.symm)
  have b := good.gap key
  have c := Nat.mul_le_mul_right (p*p) (Nat.le_of_eq low)
  rw [Nat.add_mul,Nat.mul_assoc (C+1)] at c
  rw [Nat.mul_assoc (C+1)] at a
  apply Nat.le_of_not_gt
  intro gap
  have := Nat.mul_le_mul_left (C+1) gap
  rw [Nat.mul_succ] at this
  unfold C at *
  omega

theorem enough (positive : 0 < k) (den : 0 < q) (one : q ≤ p)
    (room : (2*H+1)*(q*q) ≤ (H+k/3+1)*(p*p)) :
    Predictable (localAt k) (price H) p q B := by
  apply (fibre (relation k) den).mpr
  intro x y same
  let K := min H (k/3)
  have cap : (2*H+1)*(q*q) ≤ (H+K+1)*(p*p) := by
    by_cases hi : H ≤ k/3
    · exact Nat.mul_le_mul (by unfold K;omega) (Nat.mul_le_mul one one)
    rw [show K = k/3 by unfold K;omega]
    exact room
  have eq : price K x = price K y := sameCharge (by unfold K;omega) same
  have a := Nat.mul_le_mul_right (q*q) (together (show K ≤ H from Nat.min_le_left ..) x).2
  rw [eq,Nat.mul_right_comm (price H x),Nat.mul_assoc (price K y)] at a
  have b := Nat.mul_le_mul (together (show K ≤ H from Nat.min_le_left ..) y).1 cap
  rw [← Nat.mul_assoc (price H y),Nat.mul_right_comm (price H y)] at b
  exact Nat.le_trans (Nat.le_of_mul_le_mul_right (Nat.le_trans a b) (Nat.succ_pos _)) (Nat.le_add_right ..)

/-- A nonlinear statistic on every instruction histogram through
    k and a (⌊k/3⌋+1)-state streaming accountant have the same
    minimax factor, despite radically different access to the word. -/
theorem spectrum (positive : 0 < k) (den : 0 < q) (one : q ≤ p) :
    Predictable (localAt k) (price H) p q B ↔
      (2*H+1)*(q*q) ≤ (H+k/3+1)*(p*p) :=
  ⟨fun g => necessary g one,enough positive den one⟩

theorem equivalence (positive : 0 < k) (den : 0 < q) (one : q ≤ p) :
    Predictable (localAt k) (price H) p q 0 ↔
      ∃ (a : Accountant Bool (Fin (k/3+1))) (s : Fin (k/3+1)), a.Accurate (price H) s p q := by
  rw [spectrum positive den one,Afterglow.spectrum den one (Nat.succ_pos _),Nat.add_assoc H]

end Accelerando.Braid
