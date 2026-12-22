import Accelerando.ISA.AArch64.Panel

namespace Accelerando.AArch64.Fork
open AAPCS64

/-- A straight-line decision tree. Word offsets relative to the start
    of the executable image, including for the branch targets. -/
inductive Op where
  | xor (dst left right : Nat)
  | test (src bit : Nat) (nz : Bool) (distance : Nat)
  | jump (distance : Nat)
  | nop
  deriving Repr, DecidableEq

/-- Only forward displacements and ordinary X registers. The compared
    bit of a W register is the same bit of the corresponding X register. -/
def decode (w : Nat) : Option Op := do
  guard (w < 2^32)
  if w == 0xd503201f then return .nop
  if w / 2^25 == 0x0a then return .jump (w % 2^25)
  if w / 2^25 % 64 == 0x1b then
    guard (w / 2^18 % 2 = 0 ∧ w % 32 < 31)
    return .test (w%32) (32*(w/2^31) + (w/2^19)%32) (w.testBit 24) (w/32%8192)
  match ← Block.decode w with
  | .mix false .xor d a b =>
    guard (d < 31 ∧ a < 31 ∧ b < 31)
    return .xor d a b
  | _ => none

def parse : List Nat → Option (List Op)
  | [] => some []
  | a::b::c::d::xs => do
    guard (a < 256 ∧ b < 256 ∧ c < 256 ∧ d < 256)
    let op ← decode (a + 256*(b + 256*(c + 256*d)))
    return op :: (← parse xs)
  | _ => none

inductive Use where
  | xor (dst left right : Nat)
  | test (src : Nat)
  | jump
  | nop
  deriving Repr, DecidableEq

structure Cursor where
  pc : Nat
  regs : Registers
  log : List Use

def exec (s : Cursor) : Op → Cursor
  | .xor d n m =>
    let x := fun i => if i = d then s.regs.x n ^^^ s.regs.x m else s.regs.x i
    ⟨s.pc+1,{s.regs with x},s.log ++ [.xor d n m]⟩
  | .test n b nz k =>
    let step := if (s.regs.x n).getLsbD b = nz then k else 1
    ⟨s.pc+step,s.regs,s.log ++ [.test n]⟩
  | .jump k => ⟨s.pc+k,s.regs,s.log ++ [.jump]⟩
  | .nop => ⟨s.pc+1,s.regs,s.log ++ [.nop]⟩

def run (ops : List Op) : Nat → Cursor → Option Cursor
  | 0, s => some s
  | k+1, s => do run ops k (exec s (← ops[s.pc]?))

end Accelerando.AArch64.Fork
