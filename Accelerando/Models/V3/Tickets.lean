import Accelerando.Models.V3.Anvil

namespace Accelerando.V3.Anvil
open Joint

variable {n d i : Nat} {m : Issue} {t : Table n}

def ticket (path : Trace) (i : Nat) (s : Slot V3.Unit) :=
  if Scalar.formAt path i = .choice ∧ 4 ≤ s.start then [i] else []

def Table.choices (t : Table n) := collect t.slots (ticket t.path)

theorem tickets (h : (backend m).Run t.path t.slots d) :
    t.choices.length ≤ (d-4)*3 := by
  let q : Quote V3.Unit := ⟨.branch,1⟩
  let ps := (List.range' 4 (d-4)).map q.stamp
  have price : cost ps (backend m).supply = (d-4)*3 := by
    simp [ps,q,cost,demand,Function.comp_def,Quote.stamp,backend,rate,List.map_const']
  rw [← price]
  refine h.legal.collect_le _ _ ?_
  intro j s hit
  rw [ticket]
  split
  · next yes =>
    obtain ⟨e,got⟩ := h.named hit
    have f : e.form = .choice := by simpa [Scalar.formAt,got] using yes.1
    obtain ⟨route,early,done,_⟩ := h.valid got hit
    have inc : q.stamp (Workload.single.phase (0+s.start)) ∈ ps :=
      List.mem_map_of_mem (List.mem_range'.mpr
        ⟨s.start-4,by omega,by simp [Workload.phase]; omega⟩)
    have cost := q.covered .single s 0 inc
    rw [f] at route
    have pay : q.fee s = 1 := by
      simp only [backend,routes,List.mem_singleton] at route
      simp [q,Quote.fee,route,V3.route,demand]
    rw [pay] at cost
    simp only [Slot.delay,Nat.zero_add] at cost
    exact cost
  exact Nat.zero_le _

def unspent (ids : List Nat) (i : Nat) :=
  (ids.filter fun j => decide (i ≤ j)).length

theorem debit (ids : List Nat) (i : Nat) :
    unspent ids (i+1) ≤ unspent ids i ∧ (i ∈ ids → unspent ids (i+1) < unspent ids i) := by
  induction ids with
  | nil => simp [unspent]
  | cons j js ih =>
    simp only [unspent,List.filter_cons,List.mem_cons,decide_eq_true_eq] at ih ⊢
    split <;> split <;> try simp only [List.length_cons]
    all_goals
      refine ⟨by omega,?_⟩
      rintro (eq|mem)
      · omega
      have := ih.2 mem
      omega

theorem claim {e : Op n} (h : (backend m).Run t.path t.slots d)
    (ev : t.events[i]? = some e) (form : e.form = .choice)
    (waits : 4 ≤ t.issued i) : i ∈ t.choices := by
  have hit : t.path[i]? = some ⟨e.form,[]⟩ := by simp [Table.path,ev]
  obtain ⟨s,got⟩ := h.scheduled hit
  have early : 4 ≤ s.start := by simpa [Table.issued,got] using waits
  exact mem_collect got (by simp [ticket,Scalar.formAt,hit,form,early])

end Accelerando.V3.Anvil
