import Accelerando.Schedule.Feedback

namespace Accelerando.Joint
namespace Wiring

/-- A prefix is taken in service order, not address order. -/
def active (w : Nat → Nat) (rank : Nat → Nat → Nat) (n : Nat) (k : Pool.Key) :=
  k.1 < n ∧ rank k.1 k.2 < w k.1

variable {len count demand : Nat} {slot start : Nat → Nat}

theorem inject (w : Wiring len slot) (bound : count ≤ len) {j k : Nat}
    (rank : slot j < count) (same : slot j = slot k) : j = k := by
  have small := Nat.lt_of_lt_of_le rank bound
  exact w.unique _ _ ((w.range _).mp small) ((w.range _).mp (same ▸ small)) same

theorem matchLog (w : Wiring len slot) (bound : count ≤ len) (valid : demand ≤ count)
    {events : Station.Record Nat} {d : Nat}
    (h : Tether count start (fun j => start j+d) id
      (events.map (Prod.map (Probe.rekey slot slot) id)) demand) :
    (∀ j, slot j < count → ∃ t, (.request j,t) ∈ events ∧ t < start (slot j)) ∧
    (∀ ks t, (.demand ks,t) ∈ events → ∀ k ∈ ks, slot k < count ∧ start (slot k)+d ≤ t) ∧
    (∀ j, slot j < demand → ∃ ks t, (.demand ks,t) ∈ events ∧ j ∈ ks) := by
  refine ⟨?_,?_,?_⟩
  · intro k hk
    obtain ⟨t,mem,lt⟩ := h.before _ hk
    obtain ⟨⟨u,v⟩,here,hit⟩ := List.mem_map.mp mem
    cases u <;> simp [Probe.rekey] at hit
    obtain ⟨eq,rfl⟩ := hit
    rw [w.inject bound hk eq.symm] at lt ⊢
    exact ⟨_,here,lt⟩
  · intro ks t mem j hit
    exact h.wait (ks.map slot) t (List.mem_map.mpr ⟨_,mem,rfl⟩)
      (slot j) (List.mem_map_of_mem hit)
  intro k hk
  obtain ⟨ks,t,mem,hit⟩ := h.seen _ hk
  obtain ⟨⟨u,v⟩,here,mark⟩ := List.mem_map.mp mem
  cases u <;> simp [Probe.rekey] at mark
  obtain ⟨rfl,rfl⟩ := mark
  obtain ⟨j,there,eq⟩ := List.mem_map.mp hit
  rw [w.inject bound (Nat.lt_of_lt_of_le hk valid) eq.symm]
  exact ⟨_,_,here,there⟩

end Wiring

namespace Sluice
variable {G R : Type} [DecidableEq G] [DecidableEq R]

/-- Every active physical key is paid for and authorized. Every actual
    load must wait, even if the coverage requirement is empty. -/
structure Salvo (s : Sluice) (cap : Supply R) (r w used : Nat → Nat)
    (rank : Nat → Nat → Nat) (tape : Nat → Station.Tape Nat G R)
    (n d : Nat) (plan : Nat → Plan R) (start : Pool.Key → Nat) : Prop where
  core : Batch cap (fun i => Station.tasks (tape i)) plan (List.range n) d
  released : ∀ i, i < n → Service.From (r i) (plan i)
  ledger : s.Ledger r n d (Wiring.active w rank n) start
  link : ∀ i, i < n →
    let io := Station.log (tape i) (plan i)
    (∀ j, rank i j < w i → ∃ t, (.request j,t) ∈ io ∧ t < start (i,j)) ∧
    (∀ ks t, (.demand ks,t) ∈ io → ∀ k ∈ ks, rank i k < w i ∧ start (i,k)+s.transit ≤ t) ∧
    (∀ j, rank i j < used i → ∃ ks t, (.demand ks,t) ∈ io ∧ j ∈ ks)

theorem scatter {s : Sluice} {cap : Supply R} {r size w used : Nat → Nat}
    {rank : Nat → Nat → Nat} {tape : Nat → Station.Tape Nat G R}
    {n d : Nat} {plan : Nat → Plan R} {start : Pool.Key → Nat}
    (h : s.Coupled cap r w (fun i => (tape i).map (Station.relabel (rank i) (rank i)))
      n d plan start used)
    (layout : ∀ i, i < n → Wiring (size i) (rank i))
    (bound : ∀ i, i < n → used i ≤ w i ∧ w i ≤ size i) :
    s.Salvo cap r w used rank tape n d plan (fun k => start (k.1,rank k.1 k.2)) := by
  have core := h.core
  simp only [Station.tasks,Station.core,List.map_map,Function.comp_def,Station.relabel] at core
  refine ⟨core,h.released,⟨?_,h.ledger.last,fun k hk => h.ledger.fresh
    (k.1,rank k.1 k.2) hk⟩,?_⟩
  · refine h.ledger.paid.pull (useKey:=Wiring.active w rank n) (fun k => (k.1,rank k.1 k.2)) (fun _ a => a) ?_
    rintro ⟨i,j⟩ ⟨k,l⟩ x _ hit
    obtain ⟨rfl,eq⟩ : i = k ∧ rank i j = rank k l := Prod.mk.inj hit
    exact Prod.ext rfl ((layout i x.1).inject (bound i x.1).2 x.2 eq)
  intro i hi
  have log := h.link i hi
  rw [Station.log_rekey] at log
  exact (layout i hi).matchLog (bound i hi).2 (bound i hi).1 log

end Sluice
end Accelerando.Joint
