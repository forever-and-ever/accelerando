import Accelerando.ISA.X86.AVX2
import Accelerando.Bounds.Columns

namespace Accelerando.Lathe
open Widen X86.SysV X86.AVX2

structure Fit (x : Slice) (t : Nat) : Prop where
  source : x.p%(2*x.mode.stride) = 0
  base : x.d%32 = 0
  size : x.n = (4*t)*(2*x.mode.lanes)

variable {x : Slice} {t : Nat}

def Fit.cols (f : Fit x t) : Columns x (4*t) :=
  ⟨_,Nat.mul_pos (by decide : 0 < 2) x.mode.l,f.size⟩

theorem Fit.output (f : Fit x t) : x.n*x.mode.dst = 128*t := by
  rw [f.size,Nat.mul_assoc,Nat.mul_assoc 2,x.mode.full]
  omega

theorem Fit.trips (f : Fit x t) : 4 ≤ t := by
  have h := x.large
  have := f.base
  rw [f.output] at h
  omega

theorem Fit.range (f : Fit x t) : x.n < 2^64 := by
  have h := Nat.le_mul_of_pos_right x.n x.mode.t
  rw [f.output] at h
  have := x.room.2
  rw [f.output] at this
  omega

def opcode (m : Mode) :=
  (if m.signed then 0x20 else 0x30) + match m.size with
    | .bh => 0 | .bs => 1 | .bd => 2 | .hs => 3 | .hd => 4 | .sd => 5

def program (m : Mode) : List Nat :=
  let n := 2*m.stride
  let b := opcode m
  [0xc4,0xe2,0x7d,b,7,0xc4,0xe2,0x7d,b,0x4f,n,
   0xc4,0xe2,0x7d,b,0x57,2*n,0xc4,0xe2,0x7d,b,0x5f,3*n,
   0xc5,0xfd,0x7f,2,0xc5,0xfd,0x7f,0x4a,32,
   0xc5,0xfd,0x7f,0x52,64,0xc5,0xfd,0x7f,0x5a,96,
   0x48,0x83,0xc7,4*n,0x48,0x81,0xc2,128,0,0,0,
   0x48,0x83,0xee,8*m.lanes,0x75,0xc5,0xc5,0xf8,0x77,0xc3]

def block (m : Mode) : Image :=
  let n := 2*m.stride
  [.read m 0 0,.read m 1 n,.read m 2 (2*n),.read m 3 (3*n),
   .write 0 0,.write 1 32,.write 2 64,.write 3 96,
   .add 7 (4*n),.add 2 128,.sub (8*m.lanes),.jne]

set_option maxRecDepth 8192 in
theorem parsed (m : Mode) : body (program m) = some (block m) := by
  obtain ⟨size,sign⟩ := m
  cases size <;> cases sign <;> decide +kernel

def contract (x : Slice) : Contract Entry := abi.protect Call.regs
  ⟨fun s => num s 7 = x.p ∧ num s 6 = x.n ∧ num s 2 = x.d,
    fun s t => t.data = x.render s.data x.n⟩

end Accelerando.Lathe
