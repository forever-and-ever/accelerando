import Accelerando.Bounds.Fresh
import Accelerando.Bounds.Basis
import Accelerando.Schedule.Cadence

namespace Accelerando.Joint.Cadence

variable {X K V A : Type} {read : Nat → X → K → V} {answer : Nat → X → A}
  {x : Nat → X} {n d : Nat} {c : Cadence}

/-- Service may go to any keys in any order. The total must cover a
    determining transcript, even if all unobserved keys change. -/
def Intake (c : Cadence) (read : Nat → X → K → V) (answer : Nat → X → A)
    (x : Nat → X) (n d : Nat) :=
  ∃ seen : Nat → List K,
    Pool.Replays read answer x n (fun z => z.2 ∈ seen z.1) ∧
    c.atTick (demand (fun i => (seen i).length) (List.range n)) ≤ d

theorem intake (facts : ∀ i, Basis (read i) (answer i) (x i)) :
    c.Intake read answer x n d ↔
      c.atTick (demand (fun i => (facts i).keys.length) (List.range n)) ≤ d := by
  constructor
  · rintro ⟨seen,replay,paid⟩
    apply Nat.le_trans _ paid
    apply c.order.mpr
    apply demand_mono
    intro i hi
    refine (facts i).distinct.length_le_of_subset ?_
    exact fun _ hk => replay.collect (List.mem_range.mp hi) ((facts i).essential _ hk)
  exact fun paid => ⟨fun i => (facts i).keys,fun alt fixed i hi =>
    (facts i).sufficient _ fun k mem => fixed (i,k) mem,paid⟩

end Accelerando.Joint.Cadence
