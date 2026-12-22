import Accelerando.ISA.Symbol

namespace Accelerando.ISA

/-- A larger image need not have the same behavior off-contract.
    Equality of the execution relations at legal entries transports
    totality, safety and every charged trace, even before projection. -/
theorem decode.agree {S M P T : Type} {run other : S → M → P → Prop}
    {merge : S → M → S} {lower : P → Option T} {c : Contract S}
    (ok : Implements (decode run merge lower) c)
    (eq : ∀ s, c.pre s → ∀ m p, other s m p ↔ run s m p) :
    Implements (decode other merge lower) c ∧
      ∀ s, c.pre s → (decode other merge lower).returns s = (decode run merge lower).returns s := by
  have same (s : S) (h : c.pre s) : other s = run s :=
    funext fun m => funext fun p => propext (eq s h m p)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro s h
    simpa only [Behavior.Total,decode,Behavior.graph,same s h] using ok.total s h
  · intro s t tr h ran
    apply ok.result (tr:=tr) h
    simpa only [decode,Behavior.graph,same s h] using ran
  intro s h
  simp only [decode,Behavior.graph,same s h]

end Accelerando.ISA
