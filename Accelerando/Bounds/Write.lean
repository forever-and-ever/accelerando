import Accelerando.Core.Capacity

namespace Accelerando

variable {Key Value Event : Type}

/-- Untouched positions retain their initial value. A transfer may touch
    at most width positions, in any order and at arbitrary addresses. -/
def Written (initial final : Key → Value) (width : Nat)
    (writes : Event → Nat) (trace : List Event) : Prop :=
  ∃ touched : List Key, (∀ k, k ∉ touched → initial k = final k) ∧
    touched.length ≤ width * demand writes trace

theorem Written.work {initial final : Key → Value} {width : Nat}
    {writes : Event → Nat} {trace : List Event} {keys : List Key}
    (covered : Written initial final width writes trace)
    (unique : keys.Nodup) (changed : ∀ k ∈ keys, initial k ≠ final k) :
    keys.length ≤ width * demand writes trace := by
  obtain ⟨touched, frame, paid⟩ := covered
  apply Nat.le_trans _ paid
  apply unique.length_le_of_subset
  intro k hk
  exact Classical.byContradiction fun miss => changed k hk (frame k miss)

end Accelerando
