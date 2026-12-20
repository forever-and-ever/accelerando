import Accelerando.Models.V3.Anvil

namespace Accelerando.V3
open Joint Palette

/-- When data dependencies are checked on the live register file,
    none need to be repeated as edge checks. Keep the same slots. -/
theorem service {m : Issue} {path simple : Trace} {plan : Scalar.Plan} {d : Nat}
    (h : (backend m).Run path plan d)
    (forget : simple = path.map fun node => ⟨node.form,[]⟩) :
    (backend m).Run simple plan d := by
  subst simple
  refine ⟨⟨h.legal.valid,?_,h.legal.resources⟩,h.done⟩
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,List.all_eq_true.mpr ?_⟩
  · simpa [Fabric.model] using h.size
  rintro ⟨j,s⟩ mem
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  rw [List.zip,List.getElem?_zipWith] at hit
  cases paid : plan[i]? with
  | none => simp [paid] at hit
  | some q =>
    obtain ⟨r,read⟩ := h.named paid
    obtain ⟨job,get,ok,_⟩ := h.legal.slot paid
    simp only [Fabric.model,List.getElem?_map,List.getElem?_zipIdx,read,Option.map_some,paid,
      Nat.zero_add,Option.some.injEq] at get hit
    cases get
    cases hit
    exact Bool.and_eq_true_iff.mpr ⟨ok,rfl⟩

end Accelerando.V3
