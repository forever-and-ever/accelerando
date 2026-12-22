import Accelerando.Bounds.Experiment
import Accelerando.Schedule.Frame

namespace Accelerando.Experiment
open Joint

variable {X K V A S I T R : Type} {c : Contract S} {answer : X → A} {observe : X → K → V}
    {x : X} {p : Behavior S T} {e : Experiment c answer}
    {frame : T → Frame I R} {width : T → I → Nat}

/-- Observation law at a particular entry. Each observation belongs to
    an occurrence; the capacity of an unexecuted instruction is useless. -/
def Contacts (e : Experiment c answer) (observe : X → K → V) (x : X)
    (frame : T → Frame I R) (width : T → I → Nat) (p : Behavior S T) :=
  ∀ t tr, p.returns (e.start x) t tr → ∃ record : I → List K,
    (∀ i ∈ (frame tr).order, (record i).length ≤ width tr i) ∧
    ∀ y, (∀ i ∈ (frame tr).order, ∀ k ∈ record i, observe x k = observe y k) →
      ∃ u, p.returns (e.start y) u tr ∧ e.extract t = e.extract u

theorem Contacts.replay (law : e.Contacts observe x frame width p) :
    e.Replay observe x (fun tr => demand (width tr) (frame tr).order) p := by
  intro t tr ran
  obtain ⟨record,small,rerun⟩ := law _ _ ran
  refine ⟨(frame tr).order.flatMap record,?_,?_⟩
  · rw [List.length_flatMap]
    exact demand_mono (f := fun i => (record i).length) small
  intro y eq
  obtain ⟨s,h⟩ := rerun y fun i hi k hk => eq k (List.mem_flatMap.mpr ⟨i,hi,hk⟩)
  exact ⟨s,tr,h⟩

/-- The same trace excludes all rival placements and unroll factors.
    Preserve the single-copy inequality for other time cuts. -/
theorem Contacts.force [DecidableEq I] [DecidableEq R]
    {keys : List K} (law : e.Contacts observe x frame width p)
    (unique : keys.Nodup) (sensitive : ∀ k ∈ keys, EssentialAt observe answer x k)
    (capacity : Nat) (unit : R)
    (paid : ∀ tr i, i ∈ (frame tr).order → ∀ r ∈ (frame tr).routes i,
      width tr i ≤ capacity * meter unit ⟨0,r⟩)
    (cap : Supply R) (ok : Implements p c) :
    ∃ tr, p.Run c tr ∧ ∀ plan, Legal cap .single (frame tr).jobs plan →
      keys.length ≤ capacity * demand (meter unit) plan := by
  obtain ⟨t,tr,ran⟩ := (ok.total _ (e.legal x)).2
  obtain ⟨seen,det,le⟩ := law.replay.determines ok ran
  refine ⟨tr,⟨_,_,e.legal _,ran⟩,?_⟩
  intro plan valid
  exact Nat.le_trans (det.count unique sensitive) <|
    Nat.le_trans le (Frame.pays valid (width tr) unit capacity (paid tr))

end Accelerando.Experiment
