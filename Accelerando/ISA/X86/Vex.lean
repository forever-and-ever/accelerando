import Std

namespace Accelerando.X86.Vex

/-- One scale-one effective address, in the 64-bit address space. -/
structure Addr where
  base : Nat
  disp : Int := 0
  index : Option Nat := none
  deriving DecidableEq, Repr

inductive Cond where
  | below | atLeast | above | equal
  deriving DecidableEq, Repr

inductive Binary where
  | band | bor | bxor | subs | avg | high | above | plus | shuffle
  deriving DecidableEq, Repr

/-- Jumps name instruction indices. Literal references name aligned
    32-byte slots at the beginning of the image. -/
inductive Op where
  | zero (r : Nat)
  | imm (dst value : Nat)
  | mov (dst src : Nat)
  | lea (dst : Nat) (address : Addr)
  | add (dst n : Nat)
  | sub (dst n : Nat)
  | diff (dst src : Nat)
  | shl (dst count : Nat)
  | shr (dst count : Nat)
  | cmp (lhs rhs : Nat)
  | cmpImm (r n : Nat)
  | cmov (cc : Cond) (dst src : Nat)
  | branch (cc : Cond) (target : Nat) (wide : Bool := false)
  | hint (address : Addr)
  | movsb
  | load (dst : Nat) (address : Addr)
  | store (address : Addr) (src : Nat)
  | literal (dst slot : Nat)
  | subtract (dst src slot : Nat)
  | binary (kind : Binary) (dst lhs rhs : Nat)
  | memory (kind : Binary) (dst lhs : Nat) (address : Addr)
  | permute (dst lhs rhs imm : Nat)
  | align (dst lhs rhs imm : Nat)
  | right (dst src count : Nat)
  | signs (dst src : Nat)
  | test (r : Nat)
  | sete
  | vzu
  | ret
  deriving DecidableEq, Repr

def Cond.code : Cond → Nat
  | .below => 2
  | .atLeast => 3
  | .above => 7
  | .equal => 4

def Binary.code : Binary → Nat
  | .band => 0xdb
  | .bor => 0xeb
  | .bxor => 0xef
  | .subs => 0xd8
  | .avg => 0xe0
  | .high => 0xde
  | .above => 0x64
  | .plus => 0xfc
  | .shuffle => 0x00

def little (n : Nat) (x : Int) :=
  (List.range n).map fun j => Int.toNat (x / 256^j % 256)

def signed (n : Nat) (x : Int) : Bool := -128*256^(n-1) ≤ x && x < 128*256^(n-1)

def Addr.valid (a : Addr) : Bool :=
  a.base < 16 && a.index.all (fun r => r < 16 && r != 4) && signed 4 a.disp

def Addr.rm (a : Addr) (reg : Nat) : List Nat :=
  let mode := if a.disp = 0 && a.base%8 != 5 then 0 else if signed 1 a.disp then 1 else 2
  let sib := a.base%8 = 4 || a.index.isSome
  let head := mode*64 + reg%8*8 + (if sib then 4 else a.base%8)
  let scale := if sib then [a.index.getD 4 % 8 * 8 + a.base%8] else []
  head :: scale ++ little (if mode = 0 then 0 else if mode = 1 then 1 else 4) a.disp

def mr (reg rm : Nat) := 192 + reg%8*8 + rm%8

private def ext (reg index base : Nat) := reg/8*4 + index/8*2 + base/8

private def rex (reg index base : Nat) := 0x48 + ext reg index base

/-- VEX.L=1, W=0. Invert the extension bits and vvvv. Use the
    two-byte form exactly when the map, X and B allow it. -/
def vex (map pp dst src base : Nat) (index : Nat := 0) :=
  let flags := (15-src)*8 + 4 + pp
  let bits := ext dst index base
  if map = 1 && bits%4 = 0 then [0xc5, (1-bits/4)*128 + flags]
  else [0xc4,(7-bits)*32 + map,flags]

private def rr (m code d a b : Nat) := vex m 1 d a b ++ [code,mr d b]

private def group (sel dst n : Nat) :=
  let short := n < 128
  [rex 0 0 dst,if short then 0x83 else 0x81,mr sel dst] ++ little (if short then 1 else 4) n

private def rip (here slot : Nat) := Int.ofNat (slot*32) - Int.ofNat (here+8)

def Op.bytes (here : Nat) (loc : Nat → Nat) : Op → List Nat
  | .zero r => [0x31,mr r r]
  | .imm d n => (0xb8+d) :: little 4 n
  | .mov d a => [rex a 0 d,0x89,mr a d]
  | .lea d a => [rex d (a.index.getD 0) a.base,0x8d] ++ a.rm d
  | .add d n => group 0 d n
  | .sub d n => group 5 d n
  | .diff d a => [rex a 0 d,0x29,mr a d]
  | .shl d n => [rex 0 0 d,0xc1,mr 4 d,n]
  | .shr d n => [rex 0 0 d,0xc1,mr 5 d,n]
  | .cmp a b => [rex b 0 a,0x39,mr b a]
  | .cmpImm a n => group 7 a n
  | .cmov c d a => [rex d 0 a,0x0f,0x40+c.code,mr d a]
  | .branch cc dst wide =>
    if wide then [0x0f,0x80+cc.code] ++ little 4 (Int.ofNat (loc dst) - (here+6))
    else (0x70+cc.code) :: little 1 (Int.ofNat (loc dst) - (here+2))
  | .hint a =>
    let prefixBits := ext 0 (a.index.getD 0) a.base
    (if prefixBits = 0 then [] else [0x40+prefixBits]) ++ [0x0f,0x18] ++ a.rm 1
  | .movsb => [0xf3,0xa4]
  | .load d a => vex 1 2 d 0 a.base (a.index.getD 0) ++ [0x6f] ++ a.rm d
  | .store a s => vex 1 2 s 0 a.base (a.index.getD 0) ++ [0x7f] ++ a.rm s
  | .literal d slot => vex 1 2 d 0 0 ++ [0x6f,d%8*8+5] ++ little 4 (rip here slot)
  | .subtract d a slot => vex 1 1 d a 0 ++ [0xd8,d%8*8+5] ++ little 4 (rip here slot)
  | .binary k d a b => rr (if k == .shuffle then 2 else 1) k.code d a b
  | .memory k d a b =>
    vex (if k == .shuffle then 2 else 1) 1 d a b.base (b.index.getD 0) ++ [k.code] ++ b.rm d
  | .permute d a b n => rr 3 0x46 d a b ++ [n]
  | .align d a b n => rr 3 0x0f d a b ++ [n]
  | .right d a n => rr 1 0x71 2 d a ++ [n]
  | .signs d r => rr 1 0xd7 d 0 r
  | .test r => rr 2 0x17 r 0 r
  | .sete => [0x0f,0x94,0xc0]
  | .vzu => [0xc5,0xf8,0x77]
  | .ret => [0xc3]

def Op.width (op : Op) := (op.bytes 0 fun _ => 0).length

def Op.valid (here : Nat) (loc : Nat → Nat) (slots instructions : Nat) : Op → Bool
  | .zero r => r < 8
  | .imm d n => d < 8 && n < 2^32
  | .shl d n | .shr d n => d < 16 && 0 < n && n < 64
  | .signs d a | .mov d a | .diff d a | .cmp d a | .cmov _ d a => d < 16 && a < 16
  | .lea d a | .load d a | .store a d => d < 16 && a.valid
  | .add d n | .sub d n | .cmpImm d n => d < 16 && n < 2^31
  | .branch _ dst wide =>
    dst < instructions && signed (if wide then 4 else 1)
      (Int.ofNat (loc dst) - (here + if wide then 6 else 2))
  | .hint a => a.valid
  | .literal d s => d < 16 && s < slots && signed 4 (rip here s)
  | .subtract d a s => d < 16 && a < 16 && s < slots && signed 4 (rip here s)
  | .memory _ d a b => d < 16 && a < 16 && b.valid
  | .binary _ d a b => d < 16 && a < 16 && b < 16
  | .permute d a b n | .align d a b n => d < 16 && a < 16 && b < 16 && n < 256
  | .right d a n => d < 16 && a < 16 && n < 256
  | .test r => r < 16
  | .movsb | .sete | .vzu | .ret => true

def offset (slots : Nat) (image : List Op) (pc : Nat) :=
  slots*32 + ((image.take pc).map Op.width).sum

def assemble (slots : Nat) (image : List Op) :=
  let loc := offset slots image
  (image.mapIdx fun i op => op.bytes (loc i) loc).flatten

def encodable (slots : Nat) (image : List Op) :=
  let loc := offset slots image
  (image.mapIdx fun i op =>
    op.valid (loc i) loc slots image.length && (op.bytes (loc i) loc).length == op.width).all id

end Accelerando.X86.Vex
