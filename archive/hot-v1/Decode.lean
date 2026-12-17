import Bound

namespace Rebuild
open Flint

/-- These are the only writable registers in the slice. RDI is an
offset from the destination base, RAX the common input offset. -/
inductive Insn where
  | clear
  | load (v src off : Nat)
  | mix (v lhs src off : Nat)
  | store (v off : Nat)
  | advance (dest : Bool) (amount : Nat)
  | cmp (limit : Nat)
  | jne (back : Nat)
  deriving DecidableEq, Repr

structure Encoded where
  insn : Insn
  size : Nat
  deriving DecidableEq, Repr

-- VEX.256.66.0F; no scaled index, no register extension except B.
private def vector (ext : Bool) (vex opcode modrm : Nat) (bs : List Nat) :
    Option (Insn × List Nat) := do
  guard (vex / 128 = 1 && vex % 8 = 5)
  let r := modrm / 8 % 8
  let rm := modrm % 8
  let mode := modrm / 64
  guard (r < 2 && mode < 2)
  let (base, tail) ← match rm, bs with
    | 4, sib::tail => do
      guard (sib < 8 && sib ≠ 5)
      pure (sib + (if ext then 8 else 0), tail)
    | 7, _ => do
      guard (!ext)
      pure (7, bs)
    | _, _ => none
  let (off, rest) ← if mode = 0 then some (0, tail) else do
    let d::t := tail | none
    guard (d < 128)
    pure (d,t)
  let lhs := 15 - (vex / 8 % 16)
  if opcode = 0x7f then
    guard (rm = 7 && lhs = 0)
    return (.store r off, rest)
  guard (rm = 4)
  let src ← match base with
    | 6 => some 0  -- RSI
    | 2 => some 1  -- RDX
    | 1 => some 2  -- RCX
    | 8 => some 3  -- R8
    | _ => none
  if opcode = 0x6f then
    guard (lhs = 0)
    return (.load r src off, rest)
  guard (opcode = 0xef && lhs < 2)
  return (.mix r lhs src off, rest)

private def decodeOne : List Nat → Option (Insn × List Nat)
  | 0x31::0xc0::t => some (.clear, t)
  | 0xc5::v::op::m::t => vector false v op m t
  | 0xc4::0xc1::v::op::m::t => vector true (v + 128) op m t
  | 0x48::0x83::0xc7::n::t => if n < 128 then some (.advance true n,t) else none
  | 0x48::0x83::0xc0::n::t => if n < 128 then some (.advance false n,t) else none
  | 0x48::0x3d::a::b::c::d::t =>
    if d < 128 then some (.cmp (a+256*b+65536*c+16777216*d),t) else none
  | 0x75::n::t => if n ≥ 128 then some (.jne (256-n), t) else none
  | _ => none

private def parse : Nat → List Nat → Option (List Encoded)
  | _, [] => some []
  | 0, _ => none
  | n+1, bs => do
    let (op,t) ← decodeOne bs
    return ⟨op,bs.length - t.length⟩ :: (← parse n t)

def decode (bs : List Nat) :=
  if bs.all (· < 256) then parse bs.length bs else none

-- RAX = 0, RDI = 1, arithmetic flags = 2, vectors start at 3.
def service (i : Encoded) : Op :=
  match i.insn with
  | .clear => {bytes := i.size, pipe := .integer, destinations := [0,2]}
  | .load v _ _ => {bytes := i.size, pipe := .move, reads := 1, address := [0],
                     destinations := [3+v]}
  | .mix v a _ _ => {bytes := i.size, pipe := .vector, reads := 1, address := [0],
                      data := [3+a], destinations := [3+v]}
  | .store v _ => {bytes := i.size, pipe := .move, writes := 1, address := [1], data := [3+v]}
  | .advance dst _ =>
    let r := if dst then 1 else 0
    {bytes := i.size, pipe := .integer, data := [r], destinations := [r,2]}
  | .cmp _ => {bytes := i.size, pipe := .integer, data := [0], destinations := [2]}
  | .jne _ => {bytes := i.size, pipe := .branch, data := [2]}

def line : List Encoded := [
  ⟨.load 0 0 0,5⟩, ⟨.mix 0 0 1 0,5⟩, ⟨.mix 0 0 2 0,5⟩,
  ⟨.mix 0 0 3 0,6⟩, ⟨.store 0 0,4⟩,
  ⟨.load 1 0 32,6⟩, ⟨.mix 1 1 1 32,6⟩, ⟨.mix 1 1 2 32,6⟩,
  ⟨.mix 1 1 3 32,7⟩, ⟨.store 1 32,5⟩,
  ⟨.advance true 64,4⟩, ⟨.advance false 64,4⟩, ⟨.cmp 4096,6⟩, ⟨.jne 71,2⟩]

def init : Encoded := ⟨.clear,2⟩

def forecast : Clock :=
  measure (service init :: (List.replicate 64 (line.map service)).flatten)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem price : forecast.cycles = 256 ∧ forecast.loads = 512 := by decide +kernel

end Rebuild
