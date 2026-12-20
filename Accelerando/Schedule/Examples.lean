import Accelerando.Schedule.Exclude

namespace Accelerando.Joint.Examples

private def unit : Supply Nat := fun _ _ => 1

private def path (duration : Nat) (ports : List Nat) : Route Nat :=
  ⟨duration,ports.map fun p => {unit := p}⟩

private def fan : List (Job Nat) :=
  {routes := [path 2 [0]]} :: List.replicate 3
    {routes := [path 1 [1], path 1 [2]], needs := [{source := 0}]}

private def tailCut : Refutation Nat :=
  .propagate (.cut [⟨1,2,1⟩,⟨2,2,1⟩] [0,1,1,1])

/-- Pressure alone and edges alone both fit in three ticks. Jointly
    three consumers compete for two slots in the last tick. -/
theorem fanout :
    (∃ p, Legal unit .single (fan.map fun j => {j with needs := []}) p ∧ Done p 3) ∧
    (∃ p, Legal (fun _ _ => 3) .single fan p ∧ Done p 3) ∧
    (∃ p, Legal unit .single fan p ∧ Done p 4) ∧
    ∀ p, Legal unit .single fan p → ¬Done p 3 := by
  refine ⟨⟨[⟨0,path 2 [0]⟩,⟨0,path 1 [1]⟩,⟨0,path 1 [2]⟩,⟨1,path 1 [1]⟩],by decide +kernel⟩,
    ⟨[⟨0,path 2 [0]⟩,⟨2,path 1 [1]⟩,⟨2,path 1 [2]⟩,⟨2,path 1 [1]⟩],by decide +kernel⟩,
    ⟨[⟨0,path 2 [0]⟩,⟨2,path 1 [1]⟩,⟨2,path 1 [2]⟩,⟨3,path 1 [1]⟩],by decide +kernel⟩,
    fun _ h => ?_⟩
  exact Refutation.excludes (a := tailCut) (by decide +kernel) h

private def cross : List (Job Nat) :=
  [{routes := [path 1 [0,1], path 1 [2,3]]}, {routes := [path 1 [0,2], path 1 [1,3]]}]

private def splitCut : Refutation Nat :=
  .split 0 1 (.cut [⟨0,0,1⟩,⟨1,0,1⟩] [2,1]) (.cut [⟨2,0,1⟩,⟨3,0,1⟩] [2,1])

/-- Half of each route would fit. A job must choose a whole route. -/
theorem integral :
    (∃ p, Legal unit .single cross p ∧ Done p 2) ∧
    ∀ p, Legal unit .single cross p → ¬Done p 1 := by
  refine ⟨⟨[⟨0,path 1 [0,1]⟩,⟨1,path 1 [0,2]⟩],by decide +kernel⟩,fun _ h => ?_⟩
  exact Refutation.excludes (a := splitCut) (by decide +kernel) h

private def pipeline : Model Bool Nat where
  supply := unit
  lower serial :=
    [{routes := [path 240 [0]], needs := if serial then [{source := 0, back := 1}] else []}]

theorem recurrence :
    pipeline.clock.meets false 240 ∧ pipeline.initiation.meets false 1 ∧
    pipeline.initiation.meets true 240 ∧
    ∀ d, pipeline.initiation.meets true d → 240 ≤ d := by
  refine ⟨⟨[⟨0,path 240 [0]⟩],by decide +kernel⟩,
    ⟨1,[⟨0,path 240 [0]⟩],by decide +kernel⟩,
    ⟨240,[⟨0,path 240 [0]⟩],by decide +kernel⟩,?_⟩
  rintro d ⟨p,plan,le,h⟩
  have size : plan.length = 1 := h.length
  have atSlot := List.getElem?_eq_getElem (show 0 < plan.length by omega)
  obtain ⟨j,get,ok,edges⟩ := h.slot atSlot
  simp [pipeline] at get
  subst j
  have route := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).1
  simp only [List.mem_singleton] at route
  have step := edges {source := 0, back := 1} List.mem_cons_self
  simp [Edge.holds,Edge.accepts,atSlot,Slot.finish,route,path] at step
  omega

end Accelerando.Joint.Examples
