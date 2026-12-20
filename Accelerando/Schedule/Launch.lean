import Accelerando.Schedule.Frame
import Accelerando.Schedule.Pace

namespace Accelerando.Joint.Frame
variable {I R A : Type} {g : Frame I R} {m : I → Mark R} {origin deadline : Nat}

/-- A schedule measured from a common epoch, with a promised release
    and completion window for one call. -/
structure Slice (g : Frame I R) (m : I → Mark R) (origin deadline : Nat) : Prop where
  sound : g.Sound m
  starts : ∀ i ∈ g.order, origin ≤ (m i).enter
  ends : Done (g.plan m) (origin+deadline)

def relative (origin : Nat) (m : I → Mark R) (i : I) : Mark R :=
  ⟨(m i).enter - origin, {(m i).issue with start := (m i).issue.start - origin}⟩

theorem Slice.offset (h : g.Slice m origin deadline) {i : I} (hi : i ∈ g.order) :
    origin ≤ (m i).issue.start :=
  Nat.le_trans (h.starts i hi) (h.sound.active i hi).2.2.1

theorem Slice.rebase (h : g.Slice m origin deadline) : g.Sound (relative origin m) := by
  refine ⟨h.sound.ordered.imp (fun step => Nat.sub_le_sub_right step _),?_,?_⟩
  · intro i hi
    obtain ⟨a,b,c,rest⟩ := h.sound.active i hi
    exact ⟨a,b,Nat.sub_le_sub_right c _,rest⟩
  intro i hi e link
  obtain ⟨mem,ready⟩ := h.sound.ready i hi e link
  refine ⟨mem,?_⟩
  have := h.offset mem
  cases a : e.anchor <;> simp only [a,relative,Slot.finish] at ready ⊢ <;> omega

def delivery (g : Frame I R) (m : I → Mark R) (origin : Nat) : Delivery R :=
  ⟨origin,g.plan (relative origin m)⟩

theorem Slice.original (h : g.Slice m origin deadline) :
    (g.delivery m origin).absolute = g.plan m := by
  simp only [delivery,Delivery.absolute,plan,List.map_append,List.map_map,Function.comp_def]
  congr 1
  · apply List.map_congr_left
    intro i hi
    simp [dispatch,Slot.delay,relative,Nat.add_sub_of_le (h.starts i hi)]
  apply List.map_congr_left
  intro i hi
  simp [Slot.delay,relative,Nat.add_sub_of_le (h.offset hi)]

theorem Slice.duration (h : g.Slice m origin deadline) :
    Done (g.delivery m origin).plan deadline := by
  intro s hs
  have bound := h.ends (s.delay origin) (by rw [← h.original]; exact List.mem_map_of_mem hs)
  simp only [Slot.delay,Slot.finish] at bound ⊢
  omega

/-- Keep the pooled calendar; the change of origin is local to each
    call. The result certifies rate and maximum response together. -/
theorem launch [DecidableEq I] [DecidableEq R] {cap : Supply R} {p : Nat}
    (fixed : ∀ r t, cap r t = cap r 0)
    (batch : List A) (place : A → I → Mark R) (release : A → Nat)
    (paid : Repeats cap g.jobs p ((batch.map place).map g.plan))
    (windows : ∀ a ∈ batch, g.Slice (place a) (release a) deadline) :
    Pace cap g.jobs p deadline (batch.map fun a => g.delivery (place a) (release a)) := by
  refine Pace.of_pool paid.positive ?_ fixed ?_ ?_
  · simpa using paid.busy
  · intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    exact ⟨(windows _ ha).rebase.placed,(windows _ ha).duration⟩
  rw [List.flatMap_map,List.flatMap_def]
  have before := paid.pooled
  rw [List.map_map] at before
  rw [List.map_congr_left (g := fun a => g.plan (place a))
    (fun a ha => (windows _ ha).original)]
  exact before

end Accelerando.Joint.Frame
