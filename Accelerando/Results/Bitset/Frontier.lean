import Accelerando.Results.Bitset.Plans

namespace Accelerando.Bitset
open V3 Joint

def roster : Issue → List Witness
  | .openPipe => [.relaxed]
  | .pairs => [.split,.mixed]
  | .ports => [.scalar,.mixed]

def entries (p : Issue) := (roster p).map fun w => (w.program,w.point)

theorem points (p : Issue) : (entries p).map Prod.snd = frontier p := by cases p <;> rfl

theorem reaches (p : Issue) : ∀ e ∈ entries p, Reaches (V3.clock p) contract admits e.1 e.2 := by
  intro e mem
  obtain ⟨w,h,rfl⟩ := List.mem_map.mp mem
  cases p <;> simp [roster] at h
  · subst w; exact Witness.relaxed.reaches
  · rcases h with rfl | rfl
    · exact Witness.split.reaches
    exact Witness.mixed.reaches.relax ports_pairs
  rcases h with rfl | rfl
  · exact Witness.scalar.reaches
  exact Witness.mixed.reaches

/-- Neither assumption needs to know the frontier, or even the function.
    The upper model adds ordered dispatch; the lower grants it for free. -/
theorem between {R : Type} [DecidableEq R] (p : Issue) (m : Model V3.Trace R)
    (lower : m.Refines (backend p).model) (upper : (V3.clock p).Refines m) :
    Frontier m contract admits (entries p) :=
  interval (by rw [points]; exact excludes p) (reaches p)
    (by rw [points]; exact clean p) lower upper

theorem optimal (p : Issue) : Frontier (V3.clock p) contract admits (entries p) :=
  ⟨reaches p,by rw [points]; exact bounds p,by rw [points]; exact clean p⟩

/-- Latency alone has the same optimum even if every pair restriction
    and the entire dispatch prefix are removed on the lower side. -/
theorem minimum (p : Issue) :
    (V3.clock p).clock.Optimal contract admits (Kernel.routine Kernel.scalar.bytes) 7 := by
  refine ⟨Kernel.scalar.correct.toImplements,Kernel.scalar.admitted,?_,?_⟩
  · have upper : (V3.clock .ports).Refines (V3.clock p) := by
      cases p with
      | openPipe => exact ports_pairs.trans pairs_open
      | pairs => exact ports_pairs
      | ports => exact Model.relax rfl (fun _ _ => Nat.le_refl _)
    rintro _ ⟨_,_,pre,ran⟩
    rw [Kernel.scalar.correct.only pre ran]
    exact (upper.attains Witness.scalar.achieved).1
  intro q eligible ok _
  obtain ⟨t,tr,ran⟩ := (ok.total _ (experiment.legal full)).2
  exact ⟨tr,⟨_,_,experiment.legal full,ran⟩,fun _ hit =>
    latency eligible ok ran ((erase p).latency _ _ hit)⟩

end Accelerando.Bitset
