import Accelerando.ISA.AArch64.Harvest

namespace Accelerando.AArch64.Harvest
open Words Tile AAPCS64

variable {n : Nat} {s t : State n} {r : Registers} {old : Entry} {code : List Insn}

def cell (x : Puncture.Board n 8 Words.Byte) (k : Key n) :=
  pack fun j => x j k.1

def evaluate (x : Puncture.Board n 8 Words.Byte) (e : Expr n) :=
  e.eval mix (cell x)

structure Holds (old : Entry) (s : State n) (r : Registers) : Prop where
  frame : abi.expect r = abi.expect old.regs
  fresh : ∀ i, s.regs i = none → r.x i = old.regs.x i
  agrees : ∀ i v, s.regs i = some v → r.x i = evaluate (input old) v.term

private theorem keep (r : Registers) {d : Nat} (ok : d ≤ 17) (v : Words.Word) :
    abi.expect (put r d v) = abi.expect r := by
  have one : (put r d v).x 30 = r.x 30 := if_neg (by omega)
  have all : (fun i : Fin 11 => (put r d v).x (19+i.val)) =
      fun i => r.x (19+i.val) := by
    funext i
    exact if_neg (by omega)
  simp only [abi,view,one,all]
  rfl

private theorem Holds.relog (h : Holds old s r) (events : List (Event n)) :
    Holds old {s with log := events} r :=
  ⟨h.frame,h.fresh,h.agrees⟩

private theorem Holds.store (h : Holds old s r) {d : Nat} (ok : d ≤ 17) (v : Value n) :
    Holds old (s.record d v) (put r d (evaluate (input old) v.term)) := by
  refine ⟨(keep _ ok _).trans h.frame,?_,?_⟩
  · intro i eq
    by_cases e : i = d
    · simp [State.record,e] at eq
    exact (if_neg e).trans (h.fresh i (by simpa [State.record,e] using eq))
  intro i w eq
  by_cases e : i = d
  · have : v = w := by simpa [State.record,e] using eq
    subst w
    exact if_pos e
  exact (if_neg e).trans (h.agrees i w (by simpa [State.record,e] using eq))

private theorem Holds.next (h : Holds old s r) {i : Insn} (ok : s.next i = some t) :
    legal n (base old.regs 0) r i ∧ Holds old t (step old.data r i) := by
  cases i with
  | single d i =>
    rw [State.next] at ok
    split at ok
    · next good =>
      cases ok
      have ptr : base r 0 = base old.regs 0 := congrArg BitVec.toNat (h.fresh _ good.2.1)
      refine ⟨⟨good.1,ptr,good.2.2,by omega⟩,?_⟩
      rw [step,ptr]
      exact (h.store good.1 (probe ⟨i,good.2.2⟩ s.log.length false)).relog _
    contradiction
  | pair a b i =>
    rw [State.next] at ok
    split at ok
    · next good =>
      cases ok
      have ptr : base r 0 = base old.regs 0 := congrArg BitVec.toNat (h.fresh _ good.2.2.2.1)
      refine ⟨⟨good.1,good.2.1,good.2.2.1,ptr,good.2.2.2.2,by omega⟩,?_⟩
      rw [step,ptr,show base old.regs 0 + 8*i + 8 = base old.regs 0 + 8*(i+1) by omega]
      exact ((h.store good.1 (probe ⟨i,by omega⟩ s.log.length false)).store good.2.1
        (probe ⟨i+1,by omega⟩ s.log.length true)).relog _
    contradiction
  | mix op d a b =>
    rw [State.next] at ok
    split at ok
    · next good =>
      split at ok
      · next l u left right =>
        cases ok
        refine ⟨good,?_⟩
        rw [step,h.agrees a _ left,h.agrees b _ right]
        exact (h.store good.1 ⟨s.log.length,0,.binary op l.term u.term⟩).relog _
      contradiction
    contradiction

theorem Holds.run (h : Holds old s r) (ok : code.foldlM State.next s = some t) :
    safe n (base old.regs 0) old.data r code ∧ Holds old t (code.foldl (step old.data) r) := by
  induction code generalizing s r with
  | nil =>
    cases ok
    exact ⟨trivial,h⟩
  | cons i is ih =>
    rw [List.foldlM_cons] at ok
    cases e : s.next i with
    | none => rw [e] at ok; contradiction
    | some u =>
      rw [e] at ok
      obtain ⟨legal,next⟩ := h.next e
      obtain ⟨rest,last⟩ := ih next ok
      exact ⟨⟨legal,rest⟩,last⟩

theorem evaluate_body (old : Entry) {d : Deck n} {branch : Bool} (ok : assemble n branch code = some d) :
    safe n (base old.regs 0) old.data old.regs code ∧
    abi.observe (execute old code).regs = abi.expect old.regs ∧
    (execute old code).regs.x 0 = evaluate (input old) d.root := by
  obtain ⟨s,steps,last⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp last
  have start : Holds old (initial branch : State n) old.regs :=
    ⟨rfl,fun _ _ => rfl,fun _ _ no => nomatch no⟩
  obtain ⟨valid,final⟩ := start.run steps
  exact ⟨valid,final.frame,final.agrees _ _ read⟩

end Accelerando.AArch64.Harvest
