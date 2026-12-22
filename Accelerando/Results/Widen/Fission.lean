import Accelerando.Results.Widen.Optimal
import Accelerando.ISA.AArch64.Boundaries

namespace Accelerando.Widen
open AArch64.Extend
open AArch64.Stencil (initial)

def edit (m : Mode) (split : Nat → Bool) := Fission.image (image m) split
def recode (m : Mode) (split : Nat → Bool) := bytes (edit m split)

theorem relocation (x : Slice) (split : Nat → Bool) :
    ISA.Cursor.Rewrite x.bank x.bank (image x.mode) (edit x.mode split)
      (Fission.loc (image x.mode) split) Insn.ops Insn.ops :=
  Fission.rewrite split _ _

/-- No second proof of memory effects, loop invariants or calendar.
    Every static STP can be exchanged independently. -/
theorem fission (x : Slice) (split : Nat → Bool) :
    Certificate x (edit x.mode split) (recode x.mode split) := by
  have valid := checked x.mode
  apply certify
  apply realized x (Fission.valid split valid.1 (by rfl))
  intro s legal
  obtain ⟨p,n,d⟩ := legal.2
  obtain ⟨t,run,out⟩ := x.machine s.data ⟨initial s.regs,s.data⟩ p n d rfl
  obtain ⟨raw,actual,cost,_⟩ := (relocation x split).replay run
  exact ⟨raw,t,actual,cost.trans (erase ..),(restores run valid.2.1).restores,out⟩

def select (f : Fin 7 → Bool) : Nat → Bool
  | 23 => f 0
  | 26 => f 1
  | 29 => f 2
  | 32 => f 3
  | 40 => f 4
  | 43 => f 5
  | 49 => f 6
  | _ => false

/-- Distinct at the byte level, even though the model receives the
    same trace for all 128 choices. No assumption of encoder injectivity. -/
theorem distinct (m : Mode) {a b : Fin 7 → Bool}
    (eq : recode m (select a) = recode m (select b)) : a = b := by
  have hit (pc v w k : Nat) (h : (image m)[pc]? = some (.pair v w 2 k)) :
      select a pc = select b pc := Fission.choice (checked m).1 eq h
  funext j
  have hi := j.isLt
  have all : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases all with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hit 23 0 1 0 rfl
  · exact hit 26 2 3 2 rfl
  · exact hit 29 4 5 4 rfl
  · exact hit 32 6 7 6 rfl
  · exact hit 40 0 1 0 rfl
  · exact hit 43 2 3 2 rfl
  · exact hit 49 0 1 0 rfl

end Accelerando.Widen
