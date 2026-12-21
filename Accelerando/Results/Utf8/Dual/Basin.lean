import Accelerando.Results.Utf8.Dual.Optimum
import Accelerando.Results.Utf8.Basin

namespace Accelerando.Utf8.Dual
open Joint
open Fresh (ready)

variable {s : Sluice} {p q : Pool} {b r w : Nat → Nat} {n d t : Nat}

/-- Charge rejections at zero to the rival. Its controller, launch
    order, transit, reservation inventory and even rate can differ. -/
def Against (p : Pool) (r b w : Nat → Nat) (n t extra : Nat) :=
  ∀ {v : Sluice} {q : Pool}, v.Rate q → q.latency*p.channels ≤ p.latency*q.channels →
  ∀ x d, Challenge v r b w x n d →
    Pool.Leeway p q t d (Fresh.good b w x n) (Fresh.bad b w x n + extra)

theorem against {extra : Nat} (sorted : ∀ i j, i ≤ j → r i ≤ r j)
    (upper : t*p.channels ≤ p.frontier r w n + extra*p.latency) :
    Against p r b w n t extra := by
  intro v q rate faster x d run
  apply Pool.leeway faster upper (g:=Fresh.keep b w x)
  refine Sluice.Rival.floor run rate sorted (fun _ j => j) (fun _ _ _ h => h) ?_
  intro i _ j hj
  unfold Fresh.keep at hj
  split at hj
  · next yes => exact Fresh.essential yes hj
  omega

theorem serialMix (proof : mismatch.Closed) (c : Tuning s p)
    (size : Large b w n) (sorted : ∀ i j, i ≤ j → r i ≤ r j) :
    ∃ t, Serial c r b w n t ∧ Against p r b w n t (52*n) := by
  obtain ⟨_,run,bound⟩ := serialPlan proof c size r
  exact ⟨_,run,against sorted bound⟩

theorem pipelineMix (proof : mismatch.Closed) (c : Tuning s p) (size : Large b w n) :
    ∃ t, Online c ready b w n t ∧ Against p ready b w n t 52 := by
  have sorted : ∀ i j, i ≤ j → ready i ≤ ready j := fun _ _ _ => Nat.le_refl _
  refine ⟨_,policy proof c size sorted,against sorted ?_⟩
  unfold Convoy.deadline Convoy.boundary ready
  rw [Pool.Booking.full]
  refine Nat.le_trans (c.controller.scale.cost _ _) (Nat.add_le_add (p.volume _ w n) ?_)
  change 416*p.latency/8 ≤ _
  omega

theorem onlineMix (proof : mismatch.Closed) (c : Tuning s p)
    (size : Large b w n) (sorted : ∀ i j, i ≤ j → r i ≤ r j) :
    ∃ t, Online c r b w n t ∧ Against p r b w n t 104 := by
  refine ⟨_,policy proof c size sorted,against sorted ?_⟩
  refine Nat.le_trans (c.controller.regret r w n) (Nat.add_le_add_left ?_ _)
  change 52*p.latency+416*p.latency/8 ≤ _
  omega

variable {I : Type} {cost rival g z count : I → Nat}

theorem expected (xs : List I) (mass : I → Nat)
    (ok : ∀ i ∈ xs, Pool.Leeway p p (cost i) (rival i) (g i) (z i + 52*count i))
    (long : 1168*total xs mass count ≤ total xs mass g + total xs mass z)
    (clean : 19*total xs mass z ≤ total xs mass g) :
    10*total xs mass cost ≤ 11*total xs mass rival := by
  have bound := Pool.Leeway.weighted xs mass (b:=fun i => z i + 52*count i) ok
  rw [total_add xs mass z (fun i => 52*count i),total_mul] at bound
  exact bound.compete (k:=10) (a:=1) (b:=1) (by omega) (Nat.le_refl _) (by decide) (by decide)

/-- For every mixture with mean size at least 128 KiB per drain
    and at most 2% rejected bytes, even with a 5% rate disadvantage. -/
theorem stressed (xs : List I) (mass : I → Nat)
    (ok : ∀ i ∈ xs, Pool.Leeway p q (cost i) (rival i) (g i) (z i + 52*count i))
    (price : 20*(q.channels*p.latency) ≤ 21*(p.channels*q.latency))
    (long : 2048*total xs mass count ≤ total xs mass g + total xs mass z)
    (clean : 49*total xs mass z ≤ total xs mass g) :
    10*total xs mass cost ≤ 11*total xs mass rival := by
  have bound := Pool.Leeway.weighted xs mass (b:=fun i => z i + 52*count i) ok
  rw [total_add xs mass z (fun i => 52*count i),total_mul] at bound
  exact bound.compete (k:=21) (by omega) price (by decide) (by decide)

end Accelerando.Utf8.Dual
