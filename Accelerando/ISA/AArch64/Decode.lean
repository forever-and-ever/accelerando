import Std

namespace Accelerando.AArch64

/-- Little-endian A64, unsigned offsets, non-writeback addressing.
    X5 is the countdown register; X0 through X4 are page pointers. -/
inductive Insn where
  | init (count : Nat)
  | load (width dst base off : Nat)
  | store (width src base off : Nat)
  | loadPair (lo hi base off : Nat)
  | storePair (lo hi base off : Nat)
  | mix (width dst lhs rhs : Nat)
  | add (reg amount : Nat)
  | dec
  | bne (back : Nat)
  deriving DecidableEq, Repr

def decodeWord (w : Nat) : Option Insn := do
  guard (w < 2^32)
  let d := w % 32
  let n := w / 32 % 32
  let m := w / 65536 % 32
  let t := w / 1024 % 32
  let pair := w / 32768 % 64 * 16
  let imm := w / 1024 % 4096
  if w &&& 0xffe0001f == 0xd2800005 then return .init (w / 32 % 65536)
  if w == 0xf10004a5 then return .dec
  if w &&& 0xff80001f == 0x54800001 then return .bne (2^19 - w / 32 % 2^19)
  if w &&& 0xffe00000 == 0xad400000 && d != t then return .loadPair d t n pair
  if w &&& 0xffe00000 == 0xad000000 then return .storePair d t n pair
  if w &&& 0xffe0fc00 == 0x6e201c00 then return .mix 16 d n m
  if w &&& 0xffe0fc00 == 0x2e201c00 then return .mix 8 d n m
  match w &&& 0xffc00000 with
  | 0x3dc00000 => return .load 16 d n (16*imm)
  | 0x3d800000 => return .store 16 d n (16*imm)
  | 0xfd400000 => return .load 8 d n (8*imm)
  | 0xfd000000 => return .store 8 d n (8*imm)
  | 0x91000000 => guard (d == n && n ≤ 4); return .add d imm
  | _ => none

def decode : List Nat → Option (List Insn)
  | [] => some []
  | a::b::c::d::bs => do
    guard (a < 256 && b < 256 && c < 256 && d < 256)
    return (← decodeWord (a + 256 * (b + 256 * (c + 256 * d)))) :: (← decode bs)
  | _ => none

structure Program where
  count : Nat
  body : List Insn
  deriving DecidableEq, Repr

/-- Check the exact static path. B.NE is relative to its own PC. -/
def program (bytes : List Nat) : Option Program := do
  let .init count :: body ← decode bytes | none
  let .bne back :: .dec :: work := body.reverse | none
  guard (0 < count && back + 1 == body.length)
  guard (work.all fun i => match i with
    | .init _ | .dec | .bne _ => false
    | _ => true)
  return ⟨count, body⟩

def Program.path (p : Program) : List Insn :=
  .init p.count :: (List.replicate p.count p.body).flatten

end Accelerando.AArch64
