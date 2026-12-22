import Accelerando.Bounds.Fresh
import Accelerando.Bounds.Basis
import Accelerando.Core.Demand

namespace Accelerando.Joint

/-- Each slot carries observations from one context. Compute and
    ordering are unrestricted; the endpoint includes the last drain. -/
structure Chute where
  width : Nat
  rate : Nat
  lag : Nat

namespace Chute

variable {X K V A : Type} {c : Chute} {read : Nat → X → K → V}
    {answer : Nat → X → A} {x : Nat → X} {n d : Nat}

def Contest (c : Chute) (read : Nat → X → K → V) (answer : Nat → X → A)
    (x : Nat → X) (n d : Nat) :=
  ∃ (seen : Nat → List K) (slots : Nat → Nat),
    Pool.Replays read answer x n (fun z => z.2 ∈ seen z.1) ∧
    (∀ i, i < n → (seen i).length ≤ c.width * slots i) ∧
    demand slots (List.range n) ≤ (d-c.lag)*c.rate

/-- Exact elimination of adaptive interleavings from the relaxation.
    Only the per-call bases and their rounded prices remain. -/
theorem eliminate (facts : ∀ i, Basis (read i) (answer i) (x i))
    {work : Nat → Nat}
    (price : ∀ i, i < n → ∀ m, (facts i).keys.length ≤ c.width*m ↔ work i ≤ m) :
    c.Contest read answer x n d ↔ demand work (List.range n) ≤ (d-c.lag)*c.rate := by
  constructor
  · rintro ⟨seen,slots,replay,cells,budget⟩
    refine Nat.le_trans (demand_mono ?_) budget
    intro i hi
    have inside := List.mem_range.mp hi
    apply (price i inside _).mp
    apply Nat.le_trans _ (cells i inside)
    refine (facts i).distinct.length_le_of_subset ?_
    exact fun k hk => replay.collect inside ((facts i).essential k hk)
  intro bound
  refine ⟨fun i => (facts i).keys,work,?_,fun i hi => (price i hi _).mpr (Nat.le_refl _),bound⟩
  intro alt fixed i _
  exact (facts i).sufficient _ fun k mem => fixed (i,k) mem

end Chute
end Accelerando.Joint
