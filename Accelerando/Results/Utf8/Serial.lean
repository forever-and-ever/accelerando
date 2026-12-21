import Accelerando.Schedule.Serial
import Accelerando.Results.Utf8.Optimum

namespace Accelerando.Utf8.Fresh
open Joint

variable {p : Pool} {b r w : Nat → Nat} {k n d : Nat}

def Serial (s : p.Scale 9) (h : p.channels ≤ 16) (r b w : Nat → Nat) (n deadline : Nat) :=
  ∃ duration, deadline = serial r duration n ∧ ∀ i, i < n →
    Online s h ready (fun _ => b i) (uniform (w i)) 1 (duration i)

/-- Charge every cold start, return and drain. The rival, in
    contrast, gets to overlap contexts and pool work across calls. -/
theorem serialBound (proof : mismatch.Closed) (s : p.Scale 9) (h : p.channels ≤ 16)
    (size : Large b w n) (sorted : ∀ i j, i ≤ j → r i ≤ r j) :
    ∃ t, Serial s h r b w n t ∧
      ∀ x, (∀ i, i < n → result b w i (x i) = 1) → ∀ d, Challenge p r b w x n d →
        t*p.channels ≤ d*p.channels + n*(200*p.latency/9) ∧
        (∀ k, 200*k*n ≤ 9*demand w (List.range n) → k*t ≤ (k+1)*d) := by
  let v := route s h
  let a := fun i => v.deadline ready (uniform (w i)) 1
  have paid (i : Nat) (_ : i < n) : a i*p.channels ≤ w i*p.latency + 200*p.latency/9 := by
    have cost := v.packed (w i) 1
    rw [Nat.one_mul] at cost
    exact cost
  refine ⟨_,⟨a,rfl,?_⟩,?_⟩
  · intro i hi
    exact policy proof s h (fun _ _ => size i hi) (fun _ _ _ => Nat.le_refl _)
  intro x valid d run
  have hard := forced valid sorted run
  refine ⟨Nat.le_trans (p.drains r w paid) (Nat.add_le_add_right hard _),?_⟩
  intro k enough
  apply p.margin r w paid hard
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 9 by decide)
  rw [Nat.mul_assoc, Nat.mul_assoc n]
  have rounded := Nat.div_mul_le_self (200*p.latency) 9
  have bound := Nat.mul_le_mul_right p.latency enough
  rw [Nat.mul_comm 200, Nat.mul_comm (k*200), Nat.mul_assoc n] at bound
  exact Nat.le_trans (Nat.mul_le_mul_left k (Nat.mul_le_mul_left n rounded)) (by
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using bound)

end Accelerando.Utf8.Fresh
