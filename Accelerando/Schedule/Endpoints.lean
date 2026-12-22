import Accelerando.Schedule.Frontier

namespace Accelerando.Joint

variable {T R S : Type} [DecidableEq R]

/-- In particular, an upper example must admit a single-call schedule.
    A zero-length or unpriceable run cannot win by a vacuous rate. -/
structure Fastest (m : Model T R) (c : Contract S) (allow : Behavior S T → Prop)
    (p : Behavior S T) (ticks calls : Nat) : Prop where
  correct : Implements p c
  eligible : allow p
  finite : m.clock.Total c p
  positive : 0 < calls
  attain : ∀ t, p.Run c t → ∃ batch, batch.length = calls ∧
    Repeats m.supply (m.lower t) ticks batch
  floor : ∀ q, allow q → Implements q c → m.clock.Total c q →
    ∃ t, q.Run c t ∧ ∀ per tr, Repeats m.supply (m.lower t) per tr →
      ticks * tr.length ≤ per * calls

variable {m : Model T R} {c : Contract S} {allow : Behavior S T → Prop}
    {p : Behavior S T} {latency ticks calls : Nat}

theorem Reaches.fastest {z : Point} (h : Reaches m c allow p z)
    (bound : ∀ q, allow q → Implements q c → m.clock.Total c q →
      ∃ t, q.Run c t ∧ ∀ per tr, Repeats m.supply (m.lower t) per tr →
        z.ticks * tr.length ≤ per * z.calls)
    (pos : 0 < z.calls) : Fastest m c allow p z.ticks z.calls :=
  ⟨h.correct,h.admitted,fun t ran => ⟨_,(h.fits t ran).1⟩,
    pos,fun t ran => (h.fits t ran).2,bound⟩

/-- Marginal minima alone need not concern the same hard trace.
    To collapse the frontier require a joint exclusion. -/
theorem singleton (delay : m.clock.Optimal c allow p latency)
    (rate : Fastest m c allow p ticks calls)
    (joint : ∀ q, allow q → Implements q c → m.clock.Total c q →
      ∃ t, q.Run c t ∧ (∀ d, m.clock.meets t d → latency ≤ d) ∧
        ∀ per tr, Repeats m.supply (m.lower t) per tr → ticks * tr.length ≤ per * calls) :
    Frontier m c allow [(p,⟨latency,ticks,calls⟩)] := by
  refine ⟨?_,?_,by simp [Antichain]⟩
  · rintro _ mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨delay.correct,delay.admitted,fun t h => ⟨delay.attain t h,rate.attain t h⟩⟩
  intro q a ok finite
  obtain ⟨t,ran,one,many⟩ := joint q a ok finite
  refine ⟨_,ran,?_⟩
  rintro z ⟨lat,batch,size,h⟩
  exact ⟨_,List.mem_cons_self,one _ lat,by simpa only [size] using many _ batch h⟩

end Accelerando.Joint
