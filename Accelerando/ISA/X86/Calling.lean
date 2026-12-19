import Accelerando.Bounds.Basis
import Accelerando.Core.Calling
import Accelerando.ISA.X86.Execution

namespace Accelerando.X86.SysV

abbrev Word := BitVec 64

/-- The slot is the single word at entry RSP. It is separate from
    both the disjoint private stack and the caller-owned memory frame. MXCSR status and arithmetic flags are volatile. -/
structure Registers where
  gpr : Nat → Word
  ymm : Nat → Memory
  slot : Word
  pc : Word
  zero : Bool
  df : Bool
  x87 : Bool
  cw : BitVec 16
  mxcsrControl : BitVec 10

structure View where
  pc : Word
  sp : Word
  bx : Word
  bp : Word
  high : Fin 4 → Word
  df : Bool
  x87 : Bool
  cw : BitVec 16
  mxcsrControl : BitVec 10

def sp (r : Registers) := r.gpr 4

def view (r : Registers) (pc stack : Word) : View :=
  ⟨pc, stack, r.gpr 3, r.gpr 5, fun i => r.gpr (12 + i.val), r.df, r.x87, r.cw, r.mxcsrControl⟩

def abi : ABI Registers View where
  ready r := 128 ≤ (sp r).toNat ∧ (sp r).toNat % 16 = 8 ∧ (sp r).toNat + 8 < 2^64 ∧ r.df = false ∧ r.x87 = true
  expect r := view r (r.slot) (sp r + 8)
  observe r := view r r.pc (sp r)

def cleanup : List Nat := [0xc5, 0xf8, 0x77, 0xc3]

def resume (r : Registers) : Registers :=
  {r with
    ymm := fun i j => if i < 16 ∧ 16 ≤ j then 0 else r.ymm i j
    pc := r.slot
    gpr := fun i => if i = 4 then sp r + 8 else r.gpr i}

theorem resumed (r : Registers) (_ : abi.ready r) :
    abi.observe (resume r) = abi.expect r := by
  have high (i : Fin 4) : 12 + i.val ≠ 4 := by omega
  simp [abi, resume, view, sp, high]

theorem epilogue {M : Type} :
    Uniform (ABI.tail cleanup cleanup resume) (abi.epilogue (M := M)) () :=
  abi.tail_correct cleanup resume resumed

theorem returning {M V : Type} (see : Call Registers M → V)
    (keep : ∀ s, see {s with regs := resume s.regs} = see s) :
    Implements (ABI.tail cleanup cleanup resume) (abi.release Call.regs see) :=
  (abi.tail_release cleanup resume resumed see keep).toImplements

/-- Distinguish two ordinary callers that differ only in the return slot. -/
def continuation (branch : Bool) : Word := if branch then 0x400080 else 0x400000

def returnBasis : Basis (fun b : Bool => fun _ : Unit => b) continuation false where
  keys := [()]
  distinct := by simp
  essential := by
    intro k _
    exact ⟨true,fun i ne => absurd (Subsingleton.elim i k) ne,by decide +kernel⟩
  sufficient := by
    intro y eq
    exact congrArg continuation (eq () (by simp))

end Accelerando.X86.SysV
