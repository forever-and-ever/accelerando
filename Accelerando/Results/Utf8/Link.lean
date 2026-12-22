import Accelerando.Bounds.Chute
import Accelerando.Results.Utf8.Pool
import Accelerando.Results.Utf8.Traffic

namespace Accelerando.Utf8.Hot
open Joint X86 X86.SysV

abbrev Subject := Memory × Word
abbrev Caller := Nat → Slice.Entry
abbrev subject (e : Slice.Entry) : Subject := (e.data,e.regs.slot)
def reply (e : Slice.Entry) := Prod.map (answer (Slice.base e) (Slice.size e)) (id : Word → Word)
def cells := Basis.joint (sector (V:=BitVec 8) 1) (fun a : Word => fun _ : Unit => a)

/-- Every variation used for exclusion is legal, and both coordinates
    are extracted from the caller-visible state. -/
def trial (e : Slice.Entry) (ok : Legal e) : Experiment (Slice.function answer) (reply e) where
  start x := ⟨{e.regs with slot := x.2},x.1⟩
  legal _ := ok
  extract t := ((t.regs.gpr 0).toNat,t.regs.pc)
  result _ _ post := Prod.ext (Prod.mk.inj post.2).2 (congrArg View.pc post.1)

def link (a : Word) : Basis (fun x : Word => fun _ : Unit => x) id a where
  keys := [()]
  distinct := by simp
  essential := by
    intro k _
    have different : ∃ b, a ≠ continuation b := by
      by_cases h : a = continuation false
      · exact ⟨true,h ▸ (by decide +kernel : continuation false ≠ continuation true)⟩
      exact ⟨false,h⟩
    obtain ⟨b,ne⟩ := different
    exact ⟨_,fun j neq => (neq (Subsingleton.elim ..)).elim,ne⟩
  sufficient _ h := h () List.mem_cons_self

def Eligible (e : Caller) (w : Nat → Nat) :=
  ∀ i, Legal (e i) ∧ Guard.Hot (e i) (w i) ∧ Slice.base (e i)%32 = 0

def chute : Chute := ⟨32,2,4⟩

def Rival (e : Caller) :=
  chute.Contest (fun _ => cells) (fun i => reply (e i)) (fun i => subject (e i))

theorem exactLoad {e : Caller} {w : Nat → Nat} (hot : Eligible e w) (n d : Nat) :
    Rival e n d ↔ work w n ≤ (d-4)*2 := by
  let facts := fun i => (basis (w:=1) (by decide) (seven (hot i).2.1.2)).pair
    (link (e i).regs.slot)
  refine Chute.eliminate (c:=chute) (work:=loads w) facts ?_
  intro i _ m
  dsimp only [facts]
  rw [Basis.pair_length]
  change (sectors 1 (Slice.base (e i)) (Slice.size (e i))).length+1 ≤ 32*m ↔ _
  rw [(hot i).2.1.1,sectors,List.length_range']
  simp only [Nat.div_one,loads]
  split <;> omega

end Accelerando.Utf8.Hot
