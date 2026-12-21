import Accelerando.Schedule.Basin
import Accelerando.Results.Utf8.Optimum

namespace Accelerando.Utf8.Fresh
open Joint

variable {p : Pool} {b r w : Nat → Nat} {k n d : Nat}

def Serial (s : p.Scale 9) (h : p.channels ≤ 16) (r b w : Nat → Nat) (n deadline : Nat) :=
  ∃ duration, deadline = serial r duration n ∧ ∀ i, i < n →
    Online s h ready (fun _ => b i) (uniform (w i)) 1 (duration i)

theorem serialPlan (proof : mismatch.Closed) (s : p.Scale 9) (h : p.channels ≤ 16)
    (size : Large b w n) (r : Nat → Nat) :
    ∃ t, Serial s h r b w n t ∧
      t*p.channels ≤ p.frontier r w n + n*(200*p.latency/9) := by
  let v := route s h
  let a := fun i => v.deadline ready (uniform (w i)) 1
  have paid (i : Nat) (_ : i < n) : a i*p.channels ≤ w i*p.latency + 200*p.latency/9 := by
    have cost := v.packed (w i) 1
    rw [Nat.one_mul] at cost
    exact cost
  refine ⟨_,⟨a,rfl,?_⟩,p.drains r w paid⟩
  intro i hi
  exact policy proof s h (fun _ _ => size i hi) (fun _ _ _ => Nat.le_refl _)

/-- Charge every cold start, return and drain. The rival, in
    contrast, gets to overlap contexts and pool work across calls. -/
theorem serialBound (proof : mismatch.Closed) (s : p.Scale 9) (h : p.channels ≤ 16)
    (size : Large b w n) (sorted : ∀ i j, i ≤ j → r i ≤ r j) :
    ∃ t, Serial s h r b w n t ∧
      ∀ x, (∀ i, i < n → result b w i (x i) = 1) → ∀ d, Challenge p r b w x n d →
        t*p.channels ≤ d*p.channels + n*(200*p.latency/9) ∧
        (∀ k, 200*k*n ≤ 9*demand w (List.range n) → k*t ≤ (k+1)*d) := by
  obtain ⟨t,run,cap⟩ := serialPlan proof s h size r
  refine ⟨_,run,?_⟩
  intro x valid d rival
  have hard := forced valid sorted rival
  refine ⟨Nat.le_trans cap (Nat.add_le_add_right hard _),?_⟩
  intro k enough
  have bound := p.basin r w w cap hard
  apply bound.compete (Nat.mul_pos (by decide) p.openLane)
  have nil : Pool.missing w w n = 0 := by simp [Pool.missing,demand,List.map_const',List.sum_replicate_nat]
  rw [nil,Nat.mul_zero,Nat.zero_add,← Nat.mul_assoc,Nat.mul_comm k]
  exact enough

end Accelerando.Utf8.Fresh
