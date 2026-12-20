import Accelerando.Models.V3.Weave
import Accelerando.Schedule.Splice

namespace Accelerando.V3.Weave
open Joint
variable {I J : Type}

def Beat.lift (send : I → J) (b : Beat I) : Beat J :=
  ⟨b.form,b.inputs.map send,b.banks,b.twin.map fun (i,flag) => (send i,flag)⟩

def Stream.splice (a : Stream I) (b : Stream J) : Stream (I ⊕ J) where
  order := a.order.map .inl ++ b.order.map .inr
  beat := Sum.elim (fun i => (a.beat i).lift .inl) (fun j => (b.beat j).lift .inr)

private theorem extend {s : Stream I} {t : Stream J} {i : I} (ok : (s.beat i).well i s)
    (send : I → J) (into : ∀ v ∈ s.order, send v ∈ t.order)
    (read : ∀ v, t.beat (send v) = (s.beat v).lift send) :
    (t.beat (send i)).well (send i) t := by
  rw [read]
  refine ⟨ok.1,ok.2.1,?_⟩
  intro j lead eq
  obtain ⟨⟨v,h⟩,old,image⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj image
  obtain ⟨f,mem,pair⟩ := ok.2.2 _ _ old
  refine ⟨f,into v mem,?_⟩
  rw [read]
  simp [Beat.lift,pair]

theorem Stream.Well.splice {a : Stream I} {b : Stream J} (ha : a.Well) (hb : b.Well) :
    (a.splice b).Well := by
  constructor
  · exact List.nodup_append.mpr ⟨List.pairwise_map.mpr (ha.1.imp fun ne h => ne (Sum.inl.inj h)),
      List.pairwise_map.mpr (hb.1.imp fun ne h => ne (Sum.inr.inj h)),by simp⟩
  rintro (i | j) mem
  · refine extend (ha.2 i (by simpa [Stream.splice] using mem)) Sum.inl ?_ (fun _ => rfl)
    exact fun v hv => List.mem_append_left _ (List.mem_map_of_mem hv)
  refine extend (hb.2 j (by simpa [Stream.splice] using mem)) Sum.inr ?_ (fun _ => rfl)
  exact fun v hv => List.mem_append_right _ (List.mem_map_of_mem hv)

private theorem fee (send : I → J) (b : Beat I) :
    (b.lift send).bill = b.bill := by
  funext r
  cases h : b.twin <;> simp [Beat.lift,Beat.bill,Beat.due,Beat.setup,h]

theorem Stream.frame_splice (a : Stream I) (b : Stream J) :
    (a.splice b).frame = a.frame.splice b.frame := by
  unfold frame Frame.splice
  congr 1
  · funext i; cases i <;> rfl
  · funext i; cases i <;> simp only [splice,Sum.elim_inl,Sum.elim_inr,fee] <;> rfl
  funext i
  cases i with
  | inl i =>
    cases h : (a.beat i).twin <;> simp [splice,Beat.lift,h,Function.comp_def]
  | inr i =>
    cases h : (b.beat i).twin <;> simp [splice,Beat.lift,h,Function.comp_def]

end Accelerando.V3.Weave
