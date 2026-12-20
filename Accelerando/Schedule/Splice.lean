import Accelerando.Schedule.Launch
import Accelerando.Schedule.Quota

namespace Accelerando.Joint

def Mark.shift {R : Type} (k : Nat) (m : Mark R) :=
  {enter := k+m.enter,issue := m.issue.delay k : Mark R}

namespace Frame
variable {I J R : Type}

/-- Append two closed issue graphs. The new dispatch chain crosses
    the seam, even when there are no value links across it. -/
def splice (a : Frame I R) (b : Frame J R) : Frame (I ⊕ J) R where
  order := a.order.map .inl ++ b.order.map .inr
  front := Sum.elim a.front b.front
  routes := Sum.elim a.routes b.routes
  links := Sum.elim
    (fun i => (a.links i).map fun e => ⟨.inl e.fromJob,e.anchor,e.lag⟩)
    (fun j => (b.links j).map fun e => ⟨.inr e.fromJob,e.anchor,e.lag⟩)

variable {a : Frame I R} {b : Frame J R} {m : I → Mark R} {n : J → Mark R}
    {origin deadline window : Nat}

theorem shifted (k : Nat) (a : Frame I R) (m : I → Mark R) :
    a.plan (Mark.shift k ∘ m) = (a.plan m).map (Slot.delay k) := by
  simp [plan,dispatch,Function.comp_def,Mark.shift,Slot.delay]

theorem Resides.shift (h : a.Resides m window) (k : Nat) :
    a.Resides (Mark.shift k ∘ m) window := by
  intro i hi
  simpa [Mark.shift,Slot.delay,Slot.finish,Nat.add_assoc] using h i hi

theorem Slice.shift (h : a.Slice m origin deadline) (k : Nat) :
    a.Slice (Mark.shift k ∘ m) (k+origin) deadline := by
  refine ⟨⟨h.sound.ordered.imp fun e => Nat.add_le_add_left e k,?_,?_⟩,
    fun i hi => Nat.add_le_add_left (h.starts i hi) k,?_⟩
  · intro i mem
    obtain ⟨p,u,v,rest⟩ := h.sound.active i mem
    exact ⟨p,u,Nat.add_le_add_left v k,rest⟩
  · intro i mem e he
    obtain ⟨here,early⟩ := h.sound.ready i mem e he
    refine ⟨here,?_⟩
    cases t : e.anchor <;>
      simp only [t,Function.comp_apply,Mark.shift,Slot.delay,Slot.finish] at early ⊢ <;> omega
  rw [shifted]
  intro s hs
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
  have := h.ends v hv
  simp only [Slot.delay,Slot.finish] at this ⊢
  omega

theorem Slice.enclose {a₀ d₀ : Nat} (h : a.Slice m a₀ d₀)
    (start : origin ≤ a₀) (stop : a₀+d₀ ≤ origin+deadline) :
    a.Slice m origin deadline :=
  ⟨h.sound,fun i hi => Nat.le_trans start (h.starts i hi),
    fun s hs => Nat.le_trans (h.ends s hs) stop⟩

theorem Sound.splice (ha : a.Sound m) (hb : b.Sound n)
    (seam : ∀ i ∈ a.order, ∀ j ∈ b.order, (m i).enter ≤ (n j).enter) :
    (a.splice b).Sound (Sum.elim m n) := by
  constructor
  · simpa [Frame.splice,List.pairwise_append,List.pairwise_map] using
      And.intro ha.ordered (And.intro hb.ordered seam)
  · rintro (i|j) hi
    · exact ha.active i (by simpa [Frame.splice] using hi)
    exact hb.active j (by simpa [Frame.splice] using hi)
  rintro (i|j) hi e he
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    obtain ⟨here,ready⟩ := ha.ready i (by simpa [Frame.splice] using hi) v hv
    exact ⟨List.mem_append_left _ (List.mem_map_of_mem here),ready⟩
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
  obtain ⟨here,ready⟩ := hb.ready j (by simpa [Frame.splice] using hi) v hv
  exact ⟨List.mem_append_right _ (List.mem_map_of_mem here),ready⟩

theorem Resides.splice (ha : a.Resides m window) (hb : b.Resides n window) :
    (a.splice b).Resides (Sum.elim m n) window := by
  rintro (i|j) mem
  · exact ha _ (by simpa [Frame.splice] using mem)
  exact hb _ (by simpa [Frame.splice] using mem)

theorem plan_splice (a : Frame I R) (b : Frame J R) (m : I → Mark R) (n : J → Mark R) :
    ((a.splice b).plan (Sum.elim m n)).Perm (a.plan m ++ b.plan n) := by
  simp only [plan,splice,dispatch,List.map_append,List.map_map,Function.comp_def,
    Sum.elim_inl,Sum.elim_inr,List.append_assoc]
  apply List.Perm.append_left
  rw [← List.append_assoc,← List.append_assoc]
  exact List.perm_append_comm.append_right _

theorem Slice.splice (ha : a.Slice m origin deadline) (hb : b.Slice n origin deadline)
    (seam : ∀ i ∈ a.order, ∀ j ∈ b.order, (m i).enter ≤ (n j).enter) :
    (a.splice b).Slice (Sum.elim m n) origin deadline := by
  refine ⟨ha.sound.splice hb.sound seam,?_,?_⟩
  · rintro (i|j) mem
    · exact ha.starts _ (by simpa [Frame.splice] using mem)
    exact hb.starts _ (by simpa [Frame.splice] using mem)
  intro s hs
  rcases List.mem_append.mp ((plan_splice a b m n).mem_iff.mp hs) with l | r
  · exact ha.ends _ l
  exact hb.ends _ r

end Frame
end Accelerando.Joint
