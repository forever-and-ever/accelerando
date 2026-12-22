import Accelerando.Models.V3.Erase
import Accelerando.Results.Fold.Optimal

namespace Accelerando.Fold.Translate
open Words AArch64 Harvest

abbrev Rival (n : Nat) := Anvil.Code n 8 Byte Word (Fin 8) (Fin 2)
abbrev Record (n : Nat) := Anvil.Event n 8

def memory (n : Nat) (kind : Anvil.Load) (a b i : Nat) :
    Anvil.Read n 8 Byte Word :=
  {kind,base := 0,index := 0,dst := fun j => if j then b else a,
   pick := fun j _ _ _ =>
    if pos : i+j.toNat < n then [⟨i+j.toNat,pos⟩] else [],
   take := fun _ _ _ cells => pack (fun j => (cells j).headD 0)}

variable {A : Type}

def combine (hint : A) (op : Op) (d a b : Nat) : Anvil.Gate Word A :=
  ⟨false,d,a,b,a,a,fun _ _ => hint,fun l r _ => mix op l r⟩

def express (hint : A) (n : Nat) : List Harvest.Insn → Anvil.Code n 8 Byte Word A (Fin 2)
  | [] => .ret 0
  | .single a i::xs => .load (memory n .single a a i) (express hint n xs)
  | .pair a b i::xs => .load (memory n .pair a b i) (express hint n xs)
  | .mix op d a b::xs => .op (combine hint op d a b) (express hint n xs)

def entry (hint : A) (n : Nat) (test : Bool) (code : List Harvest.Insn) :
    Anvil.Code n 8 Byte Word A (Fin 2) :=
  if test then .test 0 0 (fun _ _ => 0) (fun _ => express hint n code)
  else express hint n code

abbrev alu := combine (0 : Fin 8)
abbrev project := express (0 : Fin 8)
abbrev branch := entry (0 : Fin 8)

variable {n d : Nat} {t : V3.Anvil.Table n} {x : V3.Scalar.Input n}
    {s u : State n} {r : Anvil.File Word} {a : Anvil.File Nat} {deck : Deck n}

abbrev terminal (n : Nat) : Record n := {form := .ret,args := [0]}
abbrev decision (n : Nat) : Record n := {form := .choice,args := [0,0]}

def can (t : V3.Anvil.Table n) (d : Nat) (i : Nat) (e : Record n) (a : Anvil.File Nat) :=
  ∀ j ∈ e.args, a j ≤ t.need i d e

structure Live (t : V3.Anvil.Table n) (x : V3.Scalar.Input n) (s : State n)
    (r : Anvil.File Word) (a : Anvil.File Nat) : Prop where
  initial : ∀ j, s.regs j = none → a j = 0
  wired : ∀ j v, s.regs j = some v →
    r j = evaluate x v.term ∧ ∃ slot, t.slots[v.source]? = some slot ∧ a j = slot.finish

theorem Live.relog (h : Live t x s r a) (es : List (Event n)) :
    Live t x {s with log := es} r a :=
  ⟨h.initial,h.wired⟩

theorem Live.store {v : Value n} {w : Word} {slot : Joint.Slot V3.Unit}
    (h : Live t x s r a) (j : Nat) (eq : w = evaluate x v.term)
    (hit : t.slots[v.source]? = some slot) :
    Live t x (s.record j v) (Anvil.put j w r) (Anvil.put j slot.finish a) := by
  constructor
  · intro i empty
    by_cases ne : i = j
    · simp [State.record,ne] at empty
    exact (if_neg ne).trans (h.initial _ (by simpa [State.record,ne] using empty))
  intro i z on
  by_cases ne : i = j
  · have same : v = z := by simpa [State.record,ne] using on
    subst z
    exact ⟨(if_pos ne).trans eq,_,hit,if_pos ne⟩
  obtain ⟨value,u,paid,stamp⟩ := h.wired _ _ (by simpa [State.record,ne] using on :
    s.regs i = some z)
  exact ⟨(if_neg ne).trans value,_,paid,(if_neg ne).trans stamp⟩

def walk (s : State n) (xs : List Harvest.Insn) := (xs.foldlM State.next s).bind finish

theorem start {ins : Harvest.Insn} (go : s.next ins = some u) :
    ∃ e, u.log = s.log ++ [e] := by
  cases ins <;> simp only [State.next] at go
  all_goals split at go <;> try contradiction
  all_goals first | (cases go; exact ⟨_,rfl⟩) |
    (split at go <;> first | contradiction | cases go; exact ⟨_,rfl⟩)

theorem future {xs : List Harvest.Insn} (h : walk s xs = some deck) :
    ∃ events, deck.events = s.log ++ events := by
  induction xs generalizing s with
  | nil =>
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp
      (show finish s = some deck from h)
    exact ⟨_,rfl⟩
  | cons i xs ih =>
    rw [walk,List.foldlM_cons] at h
    cases e : s.next i with
    | none => rw [e] at h; contradiction
    | some t =>
      rw [e] at h
      obtain ⟨l,last⟩ := ih (s := t) h
      obtain ⟨_,log⟩ := start e
      rw [last,log,List.append_assoc]
      exact ⟨_,rfl⟩

end Accelerando.Fold.Translate
