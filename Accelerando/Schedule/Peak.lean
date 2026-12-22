import Accelerando.Schedule.Endpoints
import Accelerando.Schedule.Pace

namespace Accelerando.Joint
variable {S T R : Type} [DecidableEq R] {m : Model T R} {c : Contract S}
    {allow : Behavior S T → Prop} {p : Behavior S T} {goal : Point}

/-- An upper bound with deadlines, a lower bound without them.
    These comparisons use the same program, contract and supply. -/
theorem peak (fixed : ∀ r t, m.supply r t = m.supply r 0)
    (correct : Implements p c) (included : allow p) (pos : 0 < goal.calls)
    (attain : ∀ t, p.Run c t → ∃ rs,
      rs.length = goal.calls ∧ Pace m.supply (m.lower t) goal.ticks goal.latency rs)
    (bound : ∀ q, allow q → Implements q c → ∃ t, q.Run c t ∧
      ∀ d tr, Repeats m.supply (m.lower t) d tr → goal.ticks * tr.length ≤ d * goal.calls) :
    Fastest m c allow p goal.ticks goal.calls ∧ Timely m c allow p goal := by
  refine ⟨⟨correct,included,?_,pos,?_,fun q a ok _ => bound q a ok⟩,
    correct,included,attain,?_⟩
  · intro t ran
    obtain ⟨_,_,pace⟩ := attain t ran
    obtain ⟨r,hr⟩ := List.exists_mem_of_length_pos pace.busy
    exact ⟨_,_,(pace.response r hr).1,trivial,(pace.response r hr).2⟩
  · intro t ran
    obtain ⟨_,length,pace⟩ := attain t ran
    exact ⟨_,(List.length_map _).trans length,pace.repeats fixed⟩
  intro q a ok
  obtain ⟨t,run,cheap⟩ := bound q a ok
  refine ⟨t,run,?_⟩
  intro d rs pace
  simpa only [List.length_map] using cheap d _ (pace.repeats fixed)

theorem Timely.bracket {lo : Nat} (h : Timely m c allow p goal)
    (low : m.clock.Exclusion c allow lo) :
    m.clock.Sandwich c allow p lo goal.latency := by
  refine ⟨h.correct,h.eligible,?_,low⟩
  intro t ran
  obtain ⟨_,_,pace⟩ := h.attain t ran
  obtain ⟨r,hr⟩ := List.exists_mem_of_length_pos pace.busy
  exact ⟨_,(pace.response r hr).1,trivial,(pace.response r hr).2⟩

end Accelerando.Joint
