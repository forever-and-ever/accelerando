import Accelerando.Models.Flow
import Accelerando.Models.Shared

namespace Accelerando

/-- Dependency-only timeline: no packet waits or finite windows. -/
def Flow.Timing.depth (t : Flow.Timing) (ops : List Op) : Nat :=
  let step := fun (s : Flow.State) (op : Op) =>
    let done := t.completion s op 0
    {s with ready := stamp s.ready op (done + t.lag op), span := max s.span done}
  (ops.foldl step {releaseGates := [], startGates := []}).span

/-- Concurrent timelines limited separately and jointly. At a joint rate
    of one they serialize; at two the longer one completely hides the other. -/
def overlap (weight rate a b : Nat) :=
  max (max a b) (pressure (weight * (a + b)) rate)

theorem overlap_le {weight rate a b limit : Nat} (pos : 0 < rate) :
    overlap weight rate a b ≤ limit ↔
    a ≤ limit ∧ b ≤ limit ∧ weight * (a + b) ≤ rate * limit := by
  unfold overlap
  constructor
  · intro h
    have bounds := Nat.max_le.mp h
    have each := Nat.max_le.mp bounds.1
    exact ⟨each.1, each.2, Nat.le_trans (supplied pos) (Nat.mul_le_mul_left rate bounds.2)⟩
  · rintro ⟨left, right, joint⟩
    refine Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨left, right⟩, ?_⟩
    unfold pressure
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul pos, Nat.succ_mul, Nat.mul_comm limit rate]
    omega

end Accelerando
