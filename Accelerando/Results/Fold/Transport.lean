import Accelerando.Results.Fold.Translate

namespace Accelerando.Fold.Translate
open Words AArch64 Harvest

variable {n d : Nat} {t : V3.Anvil.Table n} {x : V3.Scalar.Input n}
    {s u : State n} {r : Anvil.File Word} {a : Anvil.File Nat} {deck : Deck n}
    {m : V3.Issue}

def arrival (x : V3.Scalar.Input n) (r : Anvil.File Word) :
    Harvest.Insn → Record n × Anvil.File Word
  | .single d i =>
    let g := memory n .single d d i
    (g.event r,g.step x r)
  | .pair lo hi i =>
    let g := memory n .pair lo hi i
    (g.event r,g.step x r)
  | .mix op b l h =>
    let g := alu op b l h
    (g.event n 8,g.step r)

theorem unfolds (x : V3.Scalar.Input n) (r : Anvil.File Word)
    (i : Harvest.Insn) (xs : List Harvest.Insn) :
    Anvil.run x (project n (i::xs)) r = Anvil.Execution.prepend (arrival x r i).1
      (Anvil.run x (project n xs) (arrival x r i).2) := by
  cases i <;> rfl

theorem whereAt (place : (V3.backend m).Run (trace deck).path t.slots d)
    {e : Event n} (log : u.log = s.log ++ [e]) {xs : List Harvest.Insn}
    (done : walk u xs = some deck) :
    (trace deck).path[s.log.length]? = some e.node ∧
      ∃ slot, t.slots[s.log.length]? = some slot := by
  obtain ⟨rest,eq⟩ := future done
  have hit : (trace deck).path[s.log.length]? = some e.node := by
    simp [trace,eq,log]
  exact ⟨hit,place.scheduled hit⟩

theorem time {slot : Joint.Slot V3.Unit} {f : Block.Form}
    (hit : t.slots[s.log.length]? = some slot)
    (kind : f ∈ [Block.Form.single,.pair,.integer])
    (uses : slot.route ∈ V3.routes f) :
    t.issued s.log.length + V3.Anvil.latency f = slot.finish := by
  have price := V3.Anvil.interface_time f (by simp at kind ⊢; grind only) _ uses
  have plain : ¬ (f = .wide ∨ f = .vector) := by simp at kind; grind only
  simp [V3.Anvil.Table.issued,hit,Joint.Slot.finish,price,plain]

theorem Live.pointwise (h : Live t x s r a) {r' : Anvil.File Word} {a' : Anvil.File Nat}
    (state : ∀ j, r' j = r j) (clock : ∀ j, a' j = a j) : Live t x s r' a' := by
  rw [funext state,funext clock]
  exact h

theorem push {i : Harvest.Insn} {xs : List Harvest.Insn}
    (h : Live t x s r a) (place : (V3.backend m).Run (trace deck).path t.slots d)
    (go : s.next i = some u) (done : walk u xs = some deck) :
    let act := arrival x r i
    can t d s.log.length act.1 a ∧
      Live t x u act.2 (t.advance s.log.length act.1 a) ∧
        u.log.length = s.log.length+1 ∧
        u.log.map (·.node.form) = s.log.map (·.node.form) ++ [act.1.form] := by
  cases i with
  | single dst i =>
    rw [State.next] at go
    split at go
    · next ok =>
      cases go
      let v := probe (n := n) ⟨i,ok.2.2⟩ s.log.length false
      let e : Event n := ⟨{form := .single},[⟨i,ok.2.2⟩]⟩
      obtain ⟨node,slot,paid⟩ := whereAt (s := s) (e := e) place rfl done
      have stamp := time (s := s) (t := t) (f := .single) paid (by decide)
        (place.valid node paid).1
      refine ⟨?_,?_,by simp,by simp; rfl⟩
      · simp [can,arrival,Anvil.Read.event,memory,h.initial 0 ok.2.1]
      have value := (h.store (v := v) dst rfl paid).relog (s.log ++ [e])
      apply value.pointwise
      · intro j
        simp [Anvil.put,arrival,Anvil.Read.step,Anvil.putPair,Anvil.Read.event,Anvil.Read.select,
          memory,Anvil.Load.width,ok.2.2,Spur.Expr.cells,v,probe,evaluate,Tape.Term.eval,cell]
        grind only
      intro j
      simp [Anvil.put,arrival,Anvil.Read.event,memory,Anvil.Load.form,V3.Anvil.Table.advance,stamp]
    contradiction
  | pair lo hi i =>
    rw [State.next] at go
    split at go
    · next ok =>
      cases go
      have bound := ok.2.2.2.2
      have low : i < n := by omega
      let l := probe (n := n) ⟨i,low⟩ s.log.length false
      let b := probe (n := n) ⟨i+1,bound⟩ s.log.length true
      let e : Event n := ⟨{form := .pair},[⟨i,low⟩,⟨i+1,bound⟩]⟩
      obtain ⟨node,slot,paid⟩ := whereAt (s := s) (e := e) place rfl done
      have stamp := time (s := s) (t := t) (f := .pair) paid (by decide)
        (place.valid node paid).1
      refine ⟨?_,?_,by simp,by simp; rfl⟩
      · simp [can,arrival,Anvil.Read.event,memory,h.initial 0 ok.2.2.2.1]
      have value := ((h.store (v := l) lo rfl paid).store (v := b) hi rfl paid).relog
        (s.log ++ [e])
      apply value.pointwise
      · intro j
        simp [Anvil.put,arrival,Anvil.Read.step,Anvil.putPair,Anvil.Read.event,Anvil.Read.select,
          memory,Anvil.Load.width,low,bound,Spur.Expr.cells,l,b,probe,evaluate,Tape.Term.eval,cell]
        have := ok.2.2.1
        grind only
      intro j
      simp [Anvil.put,arrival,Anvil.Read.event,memory,Anvil.Load.form,V3.Anvil.Table.advance,stamp]
      grind only
    contradiction
  | mix op dst left right =>
    rw [State.next] at go
    split at go
    · split at go
      · next l b one two =>
        cases go
        let w : Value n := ⟨s.log.length,0,.binary op l.term b.term⟩
        let e : Event n := ⟨⟨.integer,[l.source,b.source]⟩,[]⟩
        obtain ⟨node,slot,paid⟩ := whereAt (s := s) (e := e) place rfl done
        obtain ⟨route,_,_,deps⟩ := place.valid node paid
        have stamp := time (s := s) (t := t) (f := .integer) paid (by decide) route
        obtain ⟨v,a₁,h₁,t₁⟩ := h.wired _ _ one
        obtain ⟨u,a₂,h₂,t₂⟩ := h.wired _ _ two
        refine ⟨?_,?_,by simp,by simp; rfl⟩
        · obtain ⟨_,_,_,first,early⟩ := deps l.source (by simp [e])
          obtain ⟨_,_,_,second,late⟩ := deps b.source (by simp [e])
          cases Option.some.inj (first.symm.trans h₁)
          cases Option.some.inj (second.symm.trans h₂)
          simp [can,arrival,Anvil.Gate.event,alu,combine,t₁,t₂,V3.Anvil.Table.need,
            V3.Anvil.Table.issued,paid,V3.Anvil.ready]
          omega
        have value := (h.store (v := w) dst rfl paid).relog (s.log ++ [e])
        apply value.pointwise
        · intro j
          simp [Anvil.put,arrival,Anvil.Gate.step,alu,combine,v,u,w,evaluate,Tape.Term.eval]
        intro j
        simp [arrival,Anvil.Gate.event,alu,combine,Anvil.put,V3.Anvil.Table.advance,stamp]
      contradiction
    contradiction

end Accelerando.Fold.Translate
