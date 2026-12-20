import Accelerando.Models.V3.Reckoning
import Accelerando.Specs.Words

namespace Accelerando.Turn
open AArch64.Anvil V3 Joint.Rotor

abbrev Record := Scalar.Input 14
abbrev Code (S : Type) := Anvil.Contender 14 S
abbrev Path := List (Anvil.Op 14)
abbrev Deadline := Phase → Nat

def solves {S : Type} (op : Words.Op) (p : Code S) (r : File S) (y : S → BitVec 64) :=
  ∀ x, y (run x p r).value = Words.result op x

abbrev size := (256^14)^8

def cheap (es : Path) := Anvil.meets .ports es 9
def thrifty (law : Rotor.Law) (es : Path) := traffic es ≤ 14 ∧ ∀ a, Rotor.Fits law a es 10

variable {law : Rotor.Law} {S : Type} {op : Words.Op} {p : Code S} {r : File S} {y : S → BitVec 64}

theorem compulsory (ok : solves op p r y) (x) : 14 ≤ traffic (run x p r).path :=
  mandatory 0 Anvil.changeByte y (by unfold solves at ok; simpa only [ok] using Words.recovers op 14) x

/-- Applies even if a read also computes on its steering operands. -/
theorem sprint (ok : solves op p r y) :
    Census.Density (fun x => cheap (run x p r).path) size (2^51) (2^64) := by
  intro m read unique inside
  refine Spur.Program.subset (Census.Code.index m) (Census.Code.bits 8)
    (Census.Code.index 8) (Census.Code.index 2) (q := compile p r)
    (d := 9) (k := 15) y (Words.recovers op 14) read unique ?_
      (fun i => Anvil.passes (m := .ports) (by decide) (by decide +kernel) (inside i))
  intro i
  rw [correct,ok]

private theorem common (cost : Rotor.Excess law) {x : Record} (fits : ∀ a, Rotor.Fits law a (run x p r).path 10)
    (used : traffic (run x p r).path = 14) :
    let path := (run x p r).path
    ∃ clock rates, Quotes clock (loads 0 path) rates ∧
      ((compile p r).output x).ready clock ≤ 10 ∧
      2^10 < (price ((loads 0 path).map Prod.snd) rates).sum := by
  obtain ⟨a,ha,la,_,ua⟩ := fits 0
  obtain ⟨b,hb,lb,_,ub⟩ := fits 1
  obtain ⟨c,hc,lc,_,uc⟩ := fits 2
  refine ⟨_,_,Rotor.openBook ua ub uc,?_,cost ((places.loads _ _).trans used)⟩
  let e := (compile p r).output x
  apply Nat.le_trans (e.span _ _ 0)
  apply Nat.max_le.mpr
  refine ⟨(Anvil.execute ha la).deadline,Nat.le_trans (e.span _ _ 0)
    (Nat.max_le.mpr ⟨(Anvil.execute hb lb).deadline,(Anvil.execute hc lc).deadline⟩)⟩

theorem economy (cost : Rotor.Excess law) (closed : Sealed p) (ok : solves op p r y) :
    Census.Density (fun x => thrifty law (run x p r).path) size (2^54) (2^64) := by
  refine barrier (Census.Code.bits 8) (Census.Code.index 8) (Census.Code.index 2)
    (d := 10) (k := 18) (P := fun x => thrifty law (run x p r).path) p r y ok (Words.recovers op 14) (Words.shuffled op) 0
    Anvil.changeByte closed (fun _ hit => hit.1) ?_ (fun _ hit => common cost hit.2)
  intro x hit
  obtain ⟨_,legal,live,_⟩ := hit.2 0
  exact (Anvil.execute legal live).count legal

def hard (law : Rotor.Law) (es : Path) := ¬cheap es ∧ ¬thrifty law es

theorem rare (cost : Rotor.Excess law) (closed : Sealed p) (ok : solves op p r y) :
    Census.Density (fun x => ¬hard law (run x p r).path) size (2^51 + 2^54) (2^64) := by
  refine ((sprint ok).union (economy cost closed ok)).narrow ?_
  intro x no
  exact Classical.or_iff_not_imp_left.mpr fun a => Classical.byContradiction fun b => no ⟨a,b⟩

theorem commonInput (cost : Rotor.Excess law) (closed : Sealed p) (ok : solves op p r y) :
    ∃ x, hard law (run x p r).path := by
  obtain ⟨x,h⟩ := (rare cost closed ok).escape (((Census.Code.bits 8).array 14).array 8)
    (by decide +kernel) (by decide)
  exact ⟨x,Classical.byContradiction h⟩

def frontier (d : Deadline) (t : Nat) :=
  (∀ a, 10 ≤ d a) ∧ 14 ≤ t ∧ (15 ≤ t ∨ ∃ a, 11 ≤ d a)

def meets (law : Rotor.Law) (es : Path) (d : Deadline) (t : Nat) :=
  traffic es ≤ t ∧ ∀ a, Rotor.Fits law a es (d a)

theorem lower (cost : Rotor.Excess law) (closed : Sealed p) (ok : solves op p r y) {d : Deadline} {t : Nat}
    (hit : ∀ x, meets law (run x p r).path d t) : frontier d t := by
  obtain ⟨x,slow,large⟩ := commonInput cost closed ok
  obtain ⟨space,fits⟩ := hit x
  refine ⟨fun a => Nat.le_of_not_gt (fun h =>
    slow (Anvil.later (fits a).relax (by omega))),Nat.le_trans (compulsory ok x) space,?_⟩
  by_cases big : 15 ≤ t
  · exact .inl big
  refine .inr (Classical.byContradiction fun no => large ⟨by omega,fun a => (fits a).later ?_⟩)
  have : ¬11 ≤ d a := fun yes => no ⟨a,yes⟩
  omega

end Accelerando.Turn
