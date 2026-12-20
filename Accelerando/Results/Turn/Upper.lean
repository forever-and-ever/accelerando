import Accelerando.Results.Fold.Match
import Accelerando.Results.Turn.Lower
import Accelerando.Models.V3.Carousel

namespace Accelerando.Turn
open AArch64 Harvest Words Fold Joint.Rotor

def capacity (fs : List Block.Form) := (fs.map Anvil.space).sum

abbrev core (xs : List Harvest.Insn) : Code Word := Translate.project 14 xs

theorem pure (xs : List Harvest.Insn) : Anvil.Sealed (core xs) := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    cases x with
    | mix => exact ih
    | single | pair => exact ⟨fun _ _ _ _ _ _ => rfl,ih⟩

/-- Readiness, price and capacity on exactly the path executed
    by the challenger machine. -/
theorem reflect {law : V3.Rotor.Law} {xs : List Harvest.Insn} {deck : Deck 14} {op : Op} {a : Phase} {d : Nat}
    (asm : assemble 14 false xs = some deck) (full : complete op deck.root)
    (ok : (V3.Carousel.clock law a).meets (trace deck) d) (x) :
    let out := Anvil.run x (core xs) Tile.caller.x
    out.value = result op x ∧
      Anvil.traffic out.path = capacity (V3.Carousel.forms (trace deck).path) ∧
      V3.Rotor.Fits law a out.path d := by
  obtain ⟨plan,place,posted,openAt⟩ := V3.Carousel.grants law ok
  let out := Anvil.run x (core xs) Tile.caller.x
  let t : V3.Anvil.Table 14 := ⟨out.path,plan⟩
  obtain ⟨value,legal,ready⟩ := Translate.reuse asm full place x
  obtain ⟨_,_,forms⟩ := Translate.image (t := t) place asm x
  have align : out.path.map (·.form) = V3.Carousel.forms (trace deck).path := by
    simp only [V3.Carousel.forms,trace,List.map_map,Function.comp_def]
    exact forms
  refine ⟨value,?_,plan,legal,ready,posted,?_⟩
  · rw [← align,capacity,List.map_map]; rfl
  rw [← align,V3.Carousel.selected] at openAt
  have due : t.reply = V3.Scalar.due (trace deck).path plan := by
    funext p
    have shapes : t.path.map (·.form) = (trace deck).path.map (·.form) := by
      simpa only [t,V3.Anvil.Table.path,V3.Carousel.forms,List.map_map,Function.comp_def] using align
    have same := congrArg (·[p.1]?) shapes
    simp only [List.getElem?_map] at same
    simp only [t,V3.Anvil.Table.reply,V3.Scalar.due,V3.Scalar.formAt] at same ⊢
    rw [same]
  change V3.Rotor.Open law a _ t.reply
  rw [due]; exact openAt

structure Proof (law : V3.Rotor.Law) (op : Op) (bytes : List Nat) (d : Deadline) (r : Nat) : Prop where
  correct : Implements (program 14 false bytes) (Harvest.contract 14 op)
  live : ∀ a, (V3.Carousel.clock law a).Within (Harvest.contract 14 op)
    (program 14 false bytes) (d a)
  same : ∃ xs, body bytes = some xs ∧ solves op (core xs) Tile.caller.x id ∧
    ∀ x, meets law (Anvil.run x (core xs) Tile.caller.x).path d r

def check (law : V3.Rotor.Law) (op : Op) (bytes : List Nat) (d : Deadline) (r : Nat) :=
  (readback 14 false bytes).any fun u =>
    (complete op u.root && valid u) &&
    decide (capacity (V3.Carousel.forms (trace u).path) ≤ r) &&
    (List.finRange 3).all (fun a => V3.Carousel.accepts law a (trace u) (d a))

variable {law : V3.Rotor.Law} {op : Op} {bytes : List Nat} {d : Deadline} {r : Nat}

theorem checked (ok : check law op bytes d r) : Proof law op bytes d r := by
  unfold check at ok
  cases hit : readback 14 false bytes with
  | none => rw [hit] at ok; contradiction
  | some deck =>
    rw [hit] at ok
    simp only [Option.any,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    obtain ⟨⟨⟨full,_⟩,bound⟩,fresh⟩ := ok
    have cost (a : Phase) : (V3.Carousel.clock law a).meets (trace deck) (d a) :=
      (Joint.Arbiter.reaches_iff _ _ _ _ _).mp (fresh a (List.mem_finRange a))
    have path := (verified hit full).annotate trace
    obtain ⟨xs,decode,asm⟩ := Option.bind_eq_some_iff.mp hit
    refine ⟨path.toImplements,?_,xs,decode,fun x => (reflect asm full (cost 0) x).1,?_⟩
    · rintro a _ ⟨_,_,pre,ran⟩
      rw [path.only pre ran]
      exact cost a
    intro x
    exact ⟨Nat.le_trans (Nat.le_of_eq (reflect asm full (cost 0) x).2.1) bound,
      fun a => (reflect asm full (cost a) x).2.2⟩

end Accelerando.Turn
