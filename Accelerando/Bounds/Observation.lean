import Std

namespace Accelerando

variable {Input Key Value Answer : Type}

/-- Replaying this particular trace on any agreeing input preserves the answer. -/
def DeterminesAt (observe : Input → Key → Value) (answer : Input → Answer)
    (x : Input) (seen : List Key) : Prop :=
  ∀ y, (∀ k ∈ seen, observe x k = observe y k) → answer x = answer y

/-- Changing only this observation can change the answer on x. -/
def EssentialAt (observe : Input → Key → Value) (answer : Input → Answer)
    (x : Input) (key : Key) : Prop :=
  ∃ y, (∀ k, k ≠ key → observe x k = observe y k) ∧ answer x ≠ answer y

variable {observe : Input → Key → Value} {answer : Input → Answer}
  {x : Input} {seen keys : List Key} {key : Key}

theorem DeterminesAt.mustObserve (det : DeterminesAt observe answer x seen)
    (essential : EssentialAt observe answer x key) : key ∈ seen := by
  obtain ⟨y, same, diff⟩ := essential
  apply Classical.byContradiction
  intro missing
  exact diff (det y fun k hk => same k (by rintro rfl; contradiction))

theorem DeterminesAt.count (det : DeterminesAt observe answer x seen)
    (unique : keys.Nodup) (essential : ∀ k ∈ keys, EssentialAt observe answer x k) :
    keys.length ≤ seen.length :=
  unique.length_le_of_subset fun k hk => det.mustObserve (essential k hk)

end Accelerando
