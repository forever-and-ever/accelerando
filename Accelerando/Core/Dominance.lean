import Accelerando.Core.Quantile

namespace Accelerando

variable {K : Type} {keys : List K} {curve : Nat → Nat} {x y : K → Nat}

/-- First-order stochastic order with an additive allowance, on the
    empirical distributions of two finite populations. The values do
    not have to be sorted or ordered alike. -/
def Dominates (keys : List K) (x y : K → Nat) (extra : Nat) :=
  ∀ loss : Nat → Nat, (∀ i j, i ≤ j → loss i ≤ loss j) →
    demand (loss ∘ x) keys ≤ demand (fun k => loss (y k+extra)) keys

theorem Quantile.dominate {extra : Nat} (bound : Quantile keys y curve)
    (unique : keys.Nodup) (tag : K → Nat) (small : ∀ k ∈ keys, tag k < keys.length)
    (injective : ∀ i ∈ keys, ∀ j ∈ keys, tag i = tag j → i = j)
    (price : ∀ k ∈ keys, x k ≤ curve (tag k)+extra) : Dominates keys x y extra := by
  intro loss mono
  have low : Quantile keys (fun k => loss (y k+extra)) (fun i => loss (curve i+extra)) := by
    obtain ⟨order,perm,rank⟩ := bound
    exact ⟨order,perm,fun i hi => mono _ _ (Nat.add_le_add_right (rank i hi) _)⟩
  refine Nat.le_trans ?_ low.uniform
  exact demand_embed tag unique
    (fun i hi _ => ⟨List.mem_range.mpr (small i hi),mono _ _ (price i hi)⟩)
    (fun i hi _ j hj _ => injective i hi j hj)

theorem Dominates.mean {extra : Nat} (h : Dominates keys x y extra) :
    demand x keys ≤ demand y keys + keys.length*extra := by
  have sum (ks : List K) :
      demand (fun k => y k+extra) ks = demand y ks + ks.length*extra := by
    induction ks with
    | nil => simp [demand]
    | cons k ks ih =>
      rw [List.length_cons,Nat.succ_mul,show k::ks = [k]++ks from rfl,demand_append,demand_append,ih]
      change y k+extra+_ = y k+_+_
      omega
  rw [← sum]
  exact h id (fun _ _ le => le)

theorem Dominates.tail {extra : Nat} (h : Dominates keys x y extra) (cut : Nat) :
    demand (fun k => (decide (cut+extra < x k)).toNat) keys ≤
      demand (fun k => (decide (cut < y k)).toNat) keys := by
  have le := h (fun t => (decide (cut+extra < t)).toNat) (by
    intro i j hij
    by_cases p : cut+extra < i
    · simp [p,show cut+extra < j by omega]
    simp [p])
  simpa only [Function.comp_def,Nat.add_lt_add_iff_right] using le

end Accelerando
