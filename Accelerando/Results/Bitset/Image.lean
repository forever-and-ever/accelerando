import Accelerando.Results.Bitset.Contract
import Accelerando.ISA.AArch64.Bitwise

namespace Accelerando.Bitset
open AArch64.Block

inductive Kernel where
  | scalar | split | mixed | neon | stock
  deriving DecidableEq, Repr

namespace Kernel

private def words : Kernel → List Nat
  | .scalar => [0xa9401023, 0xa9401845, 0xa9412027, 0xa9412849,
      0xca050063, 0xca060084, 0xca0900e7, 0xca0a0108, 0xa9001003, 0xa9012007]
  | .split => [0xa9401023, 0xa9401845, 0xa9412027, 0xf9400849, 0xf9400c4a,
      0xca050063, 0xca060084, 0xca0900e7, 0xca0a0108, 0xa9001003, 0xa9012007]
  | .mixed => [0x3dc00020, 0x3dc00041, 0xa9411023, 0xa9411845, 0x6e211c00,
      0xca050063, 0xca060084, 0x3d800000, 0xa9011003]
  | .neon => [0x3dc00020, 0x3dc00041, 0x3dc00422, 0x3dc00443,
      0x6e211c00, 0x6e231c42, 0x3d800000, 0x3d800402]

  | .stock => [0xad400420, 0xad400c42, 0x6e211c61, 0x6e201c40, 0xad000400]

def bytes (k : Kernel) :=
  (k.words.flatMap fun w => [w%256,w/256%256,w/65536%256,w/16777216]) ++ AArch64.AAPCS64.ret

def script (k : Kernel) := (compile 32 k.bytes).getD []
def trace (k : Kernel) := Tape.path k.script

def old (s : Entry) (i : Cell) := s.data (base s.regs 0 + i.val)

def execute (rows : Lines 32) (s : Entry) :=
  finish s (Tape.execute alphabet rows 0 eval (input s) (old s))

def routine (bytes : List Nat) : Behavior Entry (Palette.Path Form) :=
  .graph fun s t tr => ∃ rows, compile 32 bytes = some rows ∧
    t = execute rows s ∧ tr = Tape.path rows

def expected (k : Kernel) (j : Cell) : Tape.Term Key Logic :=
  let reverse := k == .stock
  .binary .xor (.read (reverse,j)) (.read (!reverse,j))

/-- A byte audit discharges these finite obligations, including the
    link between the producer graph and the symbolic answer. -/
def verified (k : Kernel) :=
  (compile 32 k.bytes).isSome && Tape.check role k.script &&
    cells.all fun j => decide (Tape.symbolic role k.script j = some (expected k j))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem verified_all (k : Kernel) : k.verified = true := by cases k <;> decide +kernel

theorem compiled (k : Kernel) : compile 32 k.bytes = some k.script := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp k.verified_all).1).1
  unfold script
  cases eq : compile 32 k.bytes <;> simp [eq] at h ⊢

theorem writeback (k : Kernel) (x : Input) (init : Cell → Byte) :
    Tape.execute alphabet k.script 0 eval x init = difference x := by
  funext j
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp k.verified_all).2 j
    (List.mem_finRange _)
  rw [Tape.sound (a := alphabet) (x := x) init 0 eval (of_decide_eq_true h)]
  cases k <;> first | rfl | exact BitVec.xor_comm _ _

theorem correct (k : Kernel) : Uniform (routine k.bytes) contract k.trace := by
  apply Uniform.graph
  intro s _
  refine ⟨execute k.script s,⟨_,k.compiled,rfl,rfl⟩,?_,?_⟩
  · unfold execute
    rw [writeback]
    exact ⟨rfl,rfl⟩
  rintro _ _ ⟨rows,e,rfl,rfl⟩
  rw [k.compiled,Option.some.injEq] at e
  subst rows
  exact ⟨rfl,rfl⟩

theorem admitted (k : Kernel) :
    Palette.Accounts experiment alphabet full (routine k.bytes) := by
  rintro _ _ ⟨rows,h,rfl,rfl⟩
  rw [k.compiled,Option.some.injEq] at h
  subst rows
  have checked := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp k.verified_all).1).2
  let init := experiment.extract (experiment.start full)
  refine ⟨_,Tape.accounts (a := alphabet) checked init 0 eval full,rfl,?_⟩
  intro y _
  refine ⟨execute k.script (start y),k.trace,⟨_,k.compiled,rfl,rfl⟩,?_⟩
  change extract (execute k.script (start y)) = Tape.execute alphabet k.script 0 eval y init
  unfold execute
  rw [inputs,writeback,writeback]
  funext j
  exact patched 65536 (difference y) (start y).data j

end Kernel
end Accelerando.Bitset
