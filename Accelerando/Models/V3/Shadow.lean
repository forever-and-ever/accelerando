import Accelerando.Models.V3.Tickets

namespace Accelerando.V3.Anvil
open AArch64.Anvil

/-- Every live register has a concrete value, an expression using
    only real replies, and one availability stamp from the plan. -/
structure Shadow {n : Nat} {S A : Type}
    (t : Table n) (x : Scalar.Input n) (r : File S) (whenReady : File Nat)
    (terms : Terms n 8 (BitVec 8) S A) : Prop where
  values : holds terms x r
  reads : ∀ j, (terms j).served x t.served
  time : ∀ j, (terms j).ready t.reply ≤ whenReady j

variable {n d i : Nat} {t : Table n} {x : Scalar.Input n} {S A B : Type}
    {r : File S} {a : File Nat} {s : Terms n 8 (BitVec 8) S A}

theorem Shadow.compute (h : Shadow t x r a s) (g : Gate S A)
    (args : ∀ j ∈ (g.event n 8).args, a j ≤ t.need i d (g.event n 8)) :
    Shadow t x (g.step r) (t.advance i (g.event n 8) a) (g.assign s) := by
  refine ⟨h.values.op g,?_,?_⟩
  · intro j
    rw [Gate.assign,put]
    split
    · exact ⟨h.reads _,h.reads _,h.reads _,h.reads _⟩
    exact h.reads _
  intro j
  simp only [Gate.event,List.forall_mem_cons] at args
  simp only [Gate.assign,Gate.event,Table.advance,put,List.mem_singleton]
  split
  · have one := Nat.le_trans (h.time _) args.1
    have two := Nat.le_trans (h.time _) args.2.1
    have three := Nat.le_trans (h.time _) args.2.2.1
    have four := Nat.le_trans (h.time _) args.2.2.2.1
    rw [Spur.Expr.ready]
    cases e : g.vector <;>
      simp [Table.need,e,ready,latency] at one two three four ⊢ <;> omega
  exact h.time _

theorem Shadow.fuse (h : Shadow t x r a s) (g : Compound S A)
    (args : ∀ j ∈ (g.event n 8).args, a j ≤ t.need i d (g.event n 8)) :
    Shadow t x (g.step r) (t.advance i (g.event n 8) a) (g.assign s) := by
  refine ⟨h.values.fuse g,?_,?_⟩
  · intro j
    rw [Compound.assign,put]
    split
    · simp only [binary,Spur.Expr.served,h.reads,and_self]
    exact h.reads _
  intro j
  simp only [Compound.event,List.forall_mem_cons,Table.need,ready] at args
  simp only [Compound.assign,Compound.event,Table.advance,put,List.mem_singleton]
  split
  · have one := Nat.le_trans (h.time _) args.1
    have two := Nat.le_trans (h.time _) args.2.1
    have three := Nat.le_trans (h.time _) args.2.2.1
    have four := Nat.le_trans (h.time _) args.2.2.2.1
    simp [binary,Spur.Expr.ready,latency] at one two three four ⊢
    omega
  exact h.time _

abbrev Probe (n : Nat) (S : Type) := Read n 8 (BitVec 8) S

private theorem receipt {g : Probe n S}
    (ev : t.events[i]? = some (g.event r)) (b : Bool) :
    t.served (i,b) = g.select b (r g.base) (r g.index) ∧
    t.reply (i,b) = t.issued i + latency g.kind.form := by
  have form : Scalar.formAt t.path i = g.kind.form := by
    simp [Scalar.formAt,Table.path,ev,Read.event]
  refine ⟨?_,?_⟩
  · funext j
    have size : Scalar.width g.kind.form b = g.kind.width b := by
      cases g.kind <;> cases b <;> rfl
    simp [Table.served,ev,Read.event,form,Read.select,size,List.take_take]
  simp only [Table.issued,Table.reply,Scalar.due,form]
  cases g.kind <;> rfl

theorem Shadow.probe (h : Shadow t x r a s) (g : Probe n S)
    (ev : t.events[i]? = some (g.event r))
    (args : ∀ j ∈ (g.event r).args, a j ≤ t.need i d (g.event r)) :
    Shadow t x (g.step x r) (t.advance i (g.event r) a) (g.assign i s) := by
  have fit (b) :
      Spur.Expr.served x t.served
        (.read (i,b) (s g.base) (s g.index) (g.select b) (g.take b)) := by
    rw [Spur.Expr.served,h.values,h.values]
    exact ⟨(receipt ev b).1,h.reads _,h.reads _⟩
  have time (b) :
      Spur.Expr.ready t.reply
        (.read (i,b) (s g.base) (s g.index) (g.select b) (g.take b)) ≤
        t.issued i + latency g.kind.form := by
    rw [Spur.Expr.ready,(receipt ev b).2]
    simp only [Read.event,List.forall_mem_cons] at args
    have one := Nat.le_trans (h.time _) args.1
    have two := Nat.le_trans (h.time _) args.2.1
    cases e : g.kind <;>
      simp [Table.need,e,ready,latency,Load.form] at one two ⊢ <;> omega
  refine ⟨h.values.load g i,?_,?_⟩
  · intro j
    simp only [Read.assign,putPair,put]
    split
    · exact fit false
    split
    · exact fit true
    exact h.reads _
  intro j
  simp only [Read.assign,putPair,put,Table.advance,Read.event,List.mem_cons,List.not_mem_nil,
    or_false]
  by_cases first : j = g.dst false
  · simpa [first] using time false
  by_cases second : j = g.dst true
  · rw [if_neg first,if_pos second,if_pos (.inr second)]
    exact time true
  simp only [if_neg first,if_neg second,if_neg (not_or.mpr ⟨first,second⟩)]
  exact h.time _

end Accelerando.V3.Anvil
