import Accelerando.ISA.AArch64.Frame
import Accelerando.Specs.Widen

namespace Accelerando.AArch64.Extend
open Widen (Mode)
open Stencil (Reg x v pred flags)
open V3.Conveyor (Op)

/-- The register-only core plus scaled arithmetic, extending loads and
    stores. Offsets on STR/STP count 128-bit registers, not bytes. -/
inductive Insn where
  | core (i : Stencil.Insn)
  | literal (d value : Nat)
  | extract (d n lo len : Nat)
  | low (d n bits : Nat)
  | scaled (d n m shift : Nat)
  | whilelo (p n b : Nat)
  | ptrue (p b : Nat)
  | load (mode : Mode) (d p base : Nat) (index : Option Nat)
  | masked (v p base b : Nat)
  | write (v base off : Nat)
  | pair (v w base off : Nat)
  deriving DecidableEq, Repr

def ret := Insn.core .ret

def Insn.word : Insn → Nat
  | .core i => i.word
  | .literal d k => 0xd2800000 + 32*k + d
  | .extract d n lo len => 0xd3400000 + lo*65536 + (lo+len-1)*1024 + n*32 + d
  | .low d n bits => 0x92400000 + (bits-1)*1024 + n*32 + d
  | .scaled d n m shift => 0x8b000000 + m*65536 + shift*1024 + n*32 + d
  | .whilelo p n b => 0x25201fe0 + 2^22*b + n*65536 + p
  | .ptrue p b => 0x2518e000 + 2^22*b + 2^(4-b)*32 + p
  | .load kind d p n index =>
    let sizes := 4*kind.a+kind.b
    let mode := if kind.signed then 15-sizes else sizes
    let tag := match index with
      | none => 0xa400a000
      | some r => 0xa4004000 + r*65536
    tag + mode*2^21 + p*1024 + n*32 + d
  | .masked d p n b => 0xe400e000 + 5*b*2^21 + p*1024 + n*32 + d
  | .write d n off => 0x3d800000 + off*1024 + n*32 + d
  | .pair d e n off => 0xad000000 + off*32768 + e*1024 + n*32 + d

def Insn.valid : Insn → Bool
  | .core i => i.valid && match i with
      | .add .. | .sub .. | .subs .. | .minus .. | .plus .. | .skip .. | .again .. | .ret => true
      | _ => false
  | .literal d k => d < 31 && k < 65536
  | .extract d n lo len => d < 31 && n < 31 && 0 < len && lo+len ≤ 64
  | .low d n bits => d < 31 && n < 31 && 0 < bits && bits < 64
  | .scaled d n m s => d < 31 && n < 31 && m < 31 && s < 64
  | .whilelo p n b => p < 2 && n < 31 && b ≤ 3
  | .ptrue p b => p < 2 && 0 < b && b ≤ 3
  | .load _ d p n k => d < 32 && p < 2 && n < 31 && (k.getD 0 < 31)
  | .masked d p n b => d < 32 && p < 2 && n < 31 && b ≤ 3
  | .write d n i => d < 32 && n < 31 && i < 4096
  | .pair d e n i => d < 32 && e < 32 && n < 31 && i < 64

def bytes (image : List Insn) :=
  (image.map Insn.word).flatMap fun w => [w%256,w/256%256,w/65536%256,w/16777216]

def Insn.ops : Insn → List (Op Reg)
  | .core i => [i.op]
  | .literal d _ => [⟨.integer,[],[x d]⟩]
  | .extract d n .. | .low d n _ => [⟨.integer,[x n],[x d]⟩]
  | .scaled d n m _ => [⟨.integer,[x n,x m],[x d]⟩]
  | .whilelo p n _ => [⟨.predicate,[x n],[pred p,flags]⟩]
  | .ptrue p _ => [⟨.predicate,[],[pred p]⟩]
  | .load _ d p n k => [⟨.wide,pred p :: x n :: k.toList.map x,[v d]⟩]
  | .masked d p n _ => [⟨.spill,[v d,x n,pred p],[]⟩]
  | .write d n _ => [⟨.spill,[v d,x n],[]⟩]
  | .pair d e n _ => [⟨.spill,[v d,x n],[]⟩,⟨.spill,[v e,x n],[]⟩]

def Insn.scratch : Insn → Bool
  | .core i => i.scratch
  | .literal d .. | .extract d .. | .low d .. | .scaled d .. => d ≤ 17
  | .load _ d .. => Stencil.vectorScratch d
  | _ => true

end Accelerando.AArch64.Extend
