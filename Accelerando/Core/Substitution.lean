import Accelerando.Bounds.Experiment

namespace Accelerando

/-- Trace-preserving refinement on legal entries. No equality of final
    registers, invisible memory or implementations is required. -/
structure Simulates {S T : Type} (c : Contract S) (q p : Behavior S T) : Prop where
  total : ∀ s, c.pre s → p.Total s → q.Total s
  matchRun : ∀ {s t tr}, c.pre s → q.returns s t tr →
    ∃ u, p.returns s u tr ∧ (c.post s u → c.post s t)

namespace Simulates

variable {S T C X K V A : Type} {c : Contract S} {p q : Behavior S T}

theorem correct (sim : Simulates c q p) (ok : Implements p c) : Implements q c := by
  refine ⟨fun s h => sim.total s h (ok.total s h),?_⟩
  intro s t tr h ran
  obtain ⟨u,old,same⟩ := sim.matchRun h ran
  exact same (ok.result h old)

theorem replay {a : X → A} {e : Experiment c a} {o : X → K → V} {x : X} {budget : T → Nat}
    (sim : Simulates c q p) (ok : Implements p c) (h : e.Replay o x budget p) :
    e.Replay o x budget q := by
  intro t tr ran
  obtain ⟨u,old,_⟩ := sim.matchRun (e.legal x) ran
  obtain ⟨ks,det,le⟩ := h.determines ok old
  refine ⟨ks,le,?_⟩
  intro y same
  have good := sim.correct ok
  obtain ⟨v,r,other⟩ := (good.total _ (e.legal y)).2
  refine ⟨v,r,other,?_⟩
  rw [e.result x t (good.result (e.legal x) ran),
      e.result y v (good.result (e.legal y) other)]
  exact det y same

theorem transport [LE C] {admit : Behavior S T → Prop} {price : T → C} {lo hi : C}
    (sim : Simulates c q p) (h : WorstCertified c admit price p lo hi) (allowed : admit q) :
    WorstCertified c admit price q lo hi := by
  refine ⟨sim.correct h.correct,allowed,?_,h.floor⟩
  rintro tr ⟨s,t,ok,ran⟩
  obtain ⟨u,old,_⟩ := sim.matchRun ok ran
  exact h.ceiling tr ⟨s,u,ok,old⟩

end Simulates
end Accelerando
