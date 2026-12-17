import Accelerando.Bounds.Observation
import Accelerando.Core.Capacity

namespace Accelerando

variable {Input Key Value Answer Event : Type}

/-- All traces whose charged reads suffice for a determining transcript
    at some input. Computation and auxiliary state are unconstrained. -/
def Accounted (observe : Input → Key → Value) (answer : Input → Answer)
    (width : Nat) (reads : Event → Nat) (trace : List Event) : Prop :=
  ∃ x seen, DeterminesAt observe answer x seen ∧ seen.length ≤ width * demand reads trace

theorem Accounted.work {observe : Input → Key → Value} {answer : Input → Answer}
    {keys : List Key} {width : Nat} {reads : Event → Nat}
    (unique : keys.Nodup) (sensitive : ∀ x k, k ∈ keys → EssentialAt observe answer x k)
    {trace : List Event} (admitted : Accounted observe answer width reads trace) :
    keys.length ≤ width * demand reads trace := by
  obtain ⟨x, seen, det, paid⟩ := admitted
  exact Nat.le_trans (det.count unique (sensitive x)) paid

theorem observation_bound {observe : Input → Key → Value} {answer : Input → Answer}
    {keys : List Key} {width rate : Nat} {reads : Event → Nat} {price : List Event → Nat}
    (unique : keys.Nodup) (sensitive : ∀ x k, k ∈ keys → EssentialAt observe answer x k)
    (law : Capacity reads price rate) (positive : 0 < width * rate)
    {trace : List Event} (admitted : Accounted observe answer width reads trace) :
    pressure keys.length (width * rate) ≤ price trace :=
  law.floor positive (admitted.work unique sensitive)

end Accelerando
