import Accelerando.ISA.AArch64.Calling
import Accelerando.ISA.AArch64.Bitwise

namespace Accelerando.AArch64.Tile
open AAPCS64 Block

abbrev Byte := BitVec 8
abbrev Contents (n : Nat) := Block.Input n → Byte

abbrev Entry := Call Registers (Nat → Byte)

def base (r : Registers) (i : Nat) := (r.x i).toNat

def separate (n p q : Nat) := p + n ≤ q ∨ q + n ≤ p

def spans (n : Nat) (r : Registers) :=
  (∀ i ∈ [0,1,2], base r i % 16 = 0 ∧ base r i + n ≤ 2^64) ∧
    separate n (base r 0) (base r 1) ∧ separate n (base r 0) (base r 2)

variable {width : Nat}

def input (s : Entry) : Contents width :=
  fun k => s.data (base s.regs (if k.1 then 2 else 1) + k.2.val)

def patch (start : Nat) (block : Fin width → Byte) (rest : Nat → Byte) (k : Nat) :=
  if h : start ≤ k ∧ k < start + width then block ⟨k-start,by omega⟩ else rest k

theorem patched (n : Nat) (block : Fin width → Byte) (rest : Nat → Byte) (i : Fin width) :
    patch n block rest (n + i.val) = block i := by
  have small := i.isLt
  simp [patch,small]

def finish (s : Entry) (block : Fin width → Byte) : Entry :=
  ⟨resume s.regs,patch (base s.regs 0) block s.data⟩

/-- Read the output through the original argument. A rival can freely
    clobber X0. The experiment below fixes that address. -/
def contract (answer : Contents width → Fin width → Byte) : Contract Entry := abi.protect Call.regs
  ⟨fun s => spans width s.regs,fun s t => t.data = patch (base s.regs 0) (answer (input s)) s.data⟩

def caller : Registers where
  x i := BitVec.ofNat 64 (65536 + i*4096)
  v _ _ := 0
  sp := 0x1000000
  pc := 0x8000000
  control := 0
  nep := false

def extract (s : Entry) (i : Fin width) := s.data (65536+i.val)

def old (s : Entry) (i : Fin width) := s.data (base s.regs 0 + i.val)

def execute (rows : Lines width) (s : Entry) :=
  finish s (Tape.execute alphabet rows 0 eval (input s) (old s))

def routine (width : Nat) (bytes : List Nat) : Behavior Entry (Palette.Path Form) :=
  .graph fun s t tr => ∃ rows, compile width bytes = some rows ∧
    t = execute rows s ∧ tr = Tape.path rows

/-- The script result must be independent of the destination's initial bytes. -/
structure Solves (bytes : List Nat) (rows : Lines width)
    (answer : Contents width → Fin width → Byte) : Prop where
  compiled : compile width bytes = some rows
  checked : Tape.check role rows
  writes : ∀ x init, Tape.execute alphabet rows 0 eval x init = answer x

theorem Solves.correct {answer : Contents width → Fin width → Byte}
    {bytes : List Nat} {rows : Lines width} (h : Solves bytes rows answer) :
    Uniform (routine width bytes) (contract answer) (Tape.path rows) := by
  apply Uniform.graph
  intro s _
  refine ⟨execute rows s,⟨_,h.compiled,rfl,rfl⟩,?_,?_⟩
  · unfold execute
    rw [h.writes]
    exact ⟨rfl,rfl⟩
  rintro _ _ ⟨body,e,rfl,rfl⟩
  rw [h.compiled,Option.some.injEq] at e
  subst body
  exact ⟨rfl,rfl⟩

end Accelerando.AArch64.Tile
