import Std

namespace Accelerando.X86.Block

/-- The register numbers and address operands come from the instruction.
    This decoder accepts a subset of encodings, not a list of programs. -/
inductive Op where
  | imm (dst value : Nat)
  | xor32 (dst src : Nat)
  | test32 (lhs rhs : Nat)
  | bsf32 (dst src : Nat)
  | cmp (lhs rhs : Nat)
  | plus (dst src : Nat)
  | adjust (dst : Nat) (subtract : Bool) (amount : Nat)
  | below (dst src : Nat)
  | move (bytes dst src : Nat)
  | broadcast (bytes dst src : Nat)
  | broadcastGPR (bytes dst src : Nat)
  | load (dst base index scale : Nat)
  | cut32 (dst src index : Nat)
  | predicate (dst src : Nat)
  | fromPredicate (dst src : Nat)
  | compareBytes (dst lhs rhs : Nat)
  | masked (dst base predicate : Nat)
  | subs (dst lhs rhs : Nat)
  | shuffle (dst table control : Nat)
  | equal (dst lhs rhs : Nat)
  | mask (dst src : Nat)
  deriving DecidableEq, Repr

inductive Exit where
  | go (pc : Nat)
  | test (zero : Bool) (taken fall : Nat)
  | carry (taken fall : Nat)
  deriving DecidableEq, Repr

structure Code where
  ops : List Op
  out : Exit
  deriving DecidableEq, Repr

private def reg (modrm : Nat) := modrm / 8 % 8
private def rm (modrm : Nat) := modrm % 8

private def little (xs : List Nat) := xs.foldr (fun b n => b + 256*n) 0

private def imm (bytes opcode : Nat) (xs : List Nat) : Option (Op × List Nat) := do
  guard (0xb8 ≤ opcode && opcode ≤ 0xbf && bytes ≤ xs.length)
  return (.imm (opcode-0xb8) (little (xs.take bytes)),xs.drop bytes)

/-- Register form, VEX.256.66, low bank, inverted vvvv.
    Bit 7 is inverted R in C5 but W in the last byte of C4. -/
private def vector (high vex modrm : Nat) (op : Nat → Nat → Nat → Op)
    (tail : List Nat) : Option (Op × List Nat) := do
  guard (vex / 128 = high && vex % 8 = 5 && modrm ≥ 192)
  return (op (reg modrm) (15 - vex / 8 % 16) (rm modrm),tail)

private def pair (modrm : Nat) (op : Nat → Nat → Op) (tail : List Nat) :
    Option (Op × List Nat) := do
  guard (modrm ≥ 192)
  return (op (reg modrm) (rm modrm),tail)

/-- EVEX.256 register forms: both sources in 16–23, unmasked,
    destination either in the same bank or a predicate. -/
private def high (v m : Nat) (op : Nat → Nat → Nat → Op) (dst : Nat)
    (xs : List Nat) : Option (Op × List Nat) := do
  guard (v < 128 && v % 8 = 5 && m ≥ 192)
  return (op dst (31 - v/8) (16 + rm m),xs)

private def instruction : List Nat → Option (Op × List Nat)
  | 0xc4::0xe1::0xf9::0x6e::m::xs => pair m (.move 8) xs
  | 0xc5::0xf9::0x6e::m::xs => pair m (.move 4) xs
  | 0xc4::0xe2::0x7d::0x59::m::xs => pair m (.broadcast 8) xs
  | 0xc4::0xe2::0x7d::0x78::m::xs => pair m (.broadcast 1) xs
  | 0xc5::0xfe::0x6f::m::sib::xs => do
    guard (m < 64 && rm m = 4 && reg sib ≠ 4 && rm sib ≠ 5)
    return (.load (reg m) (rm sib) (reg sib) (2^(sib/64)),xs)
  | 0xc4::0xe2::v::0xf5::m::xs => do
    guard (v < 128 && v % 8 = 0)
    pair m (fun d a => .cut32 d a (15 - v/8%16)) xs
  | 0xc5::0xfb::0x92::m::xs => pair m .predicate xs
  | 0xc5::0xfb::0x93::m::xs => pair m .fromPredicate xs
  | 0x62::0xe2::0xfd::0x28::0x7c::m::xs => pair m (fun d => .broadcastGPR 8 (d+16)) xs
  | 0x62::0xe2::0x7d::0x28::0x7a::m::xs => pair m (fun d => .broadcastGPR 1 (d+16)) xs
  | 0x62::0xa1::v::0x20::0xd8::m::xs => high v m .subs (reg m+16) xs
  | 0x62::0xa2::v::0x20::0x00::m::xs => high v m .shuffle (reg m+16) xs
  | 0x62::0xb1::v::0x20::0x74::m::xs => high v m .compareBytes (reg m) xs
  | 0x62::bank::0x7f::v::0x6f::m::xs => do
    guard (bank = 0xf1 || bank = 0xe1)
    guard (0xa9 ≤ v && v ≤ 0xaf && m < 64 && rm m ≠ 4 && rm m ≠ 5)
    return (.masked (if bank = 0xe1 then reg m + 16 else reg m) (rm m) (v%8),xs)
  | 0xc5::v::0xd8::m::xs => vector 1 v m .subs xs
  | 0xc4::0xe2::v::0x00::m::xs => vector 0 v m .shuffle xs
  | 0xc5::v::0x74::m::xs => vector 1 v m .equal xs
  | 0xc5::0xfd::0xd7::m::xs => pair m .mask xs
  | 0x31::m::xs => pair m (fun a b => .xor32 b a) xs
  | 0x85::m::xs => pair m .test32 xs
  | 0x0f::0xbc::m::xs => pair m .bsf32 xs
  | 0x48::0x39::m::xs => pair m (fun a b => .cmp b a) xs
  | 0x48::0x01::m::xs => pair m (fun a b => .plus b a) xs
  | 0x48::0x0f::0x42::m::xs => pair m .below xs
  | 0x48::0x83::m::a::xs => do
    guard (m ≥ 192 && (reg m = 0 || reg m = 5) && a < 128)
    return (.adjust (rm m) (reg m == 5) a,xs)
  | 0x48::o::xs => imm 8 o xs
  | o::xs => imm 4 o xs
  | [] => none

private def branch (pc op d : Nat) : Option Code := do
  let fall := pc + 2
  let bias := if d < 128 then 0 else 256
  guard (bias ≤ fall + d)
  let dest := fall + d - bias
  return ⟨[],if op = 0xeb then .go dest else if op = 0x72 then .carry dest fall
    else .test (op == 0x74) dest fall⟩

/-- End a block at a branch, the end of the region, or a requested
    boundary. A cut cannot skip bytes or change a branch destination. -/
private def read (cuts : List Nat) : Nat → Nat → List Nat → Option Code
  | 0, _, _ => none
  | fuel+1, pc, xs => do
    if let op::d::_ := xs then
      if op = 0xeb || op = 0x72 || op = 0x74 || op = 0x75 then return ← branch pc op d
    let (op,tail) ← instruction xs
    let next := pc + (xs.length - tail.length)
    if tail.isEmpty || cuts.contains next then return ⟨[op],.go next⟩
    let rest ← read cuts fuel next tail
    return ⟨op::rest.ops,rest.out⟩

def fetch (code cuts : List Nat) (pc : Nat) : Option Code := do
  guard (code.all (· < 256))
  read cuts code.length pc (code.drop pc)

end Accelerando.X86.Block
