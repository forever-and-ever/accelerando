import Accelerando.ISA.AArch64.Routine

namespace Accelerando.AArch64.Shove
open Stencil (File Reg x v flags qload)
open Extend (Decoder)
open V3.Conveyor (Op)

/-- Advanced SIMD loads, widening shifts and stores with the integer
    glue of a counted loop. Offsets are unsigned and count 16-byte
    registers. No writeback. -/
inductive Insn where
  | movz (d imm : Nat)              -- MOV Wd, #imm
  | add (d n imm : Nat)             -- ADD Xd, Xn, #imm
  | plus (d n m : Nat)              -- ADD Xd, Xn, Xm
  | subs (d n imm : Nat)            -- SUBS Wd, Wn, #imm
  | ldp (a b n off : Nat)           -- LDP Qa, Qb, [Xn, #16*off]
  | ushll (d n shift : Nat)         -- USHLL Vd.8H, Vn.8B, #shift
  | ushll2 (d n shift : Nat)        -- USHLL2 Vd.8H, Vn.16B, #shift
  | str (a n off : Nat)             -- STR Qa, [Xn, #16*off]
  | stp (a b n off : Nat)           -- STP Qa, Qb, [Xn, #16*off]
  | bne (distance : Nat)            -- B.NE backwards
  | ret
  deriving DecidableEq, Repr

def Insn.word : Insn → Nat
  | .movz d k => 0x52800000 + k*32 + d
  | .add d n k => 0x91000000 + k*1024 + n*32 + d
  | .plus d n m => 0x8b000000 + m*65536 + n*32 + d
  | .subs d n k => 0x71000000 + k*1024 + n*32 + d
  | .ldp a b n off => 0xad400000 + off*32768 + b*1024 + n*32 + a
  | .ushll d n k => 0x2f08a400 + k*65536 + n*32 + d
  | .ushll2 d n k => 0x6f08a400 + k*65536 + n*32 + d
  | .str a n off => 0x3d800000 + off*1024 + n*32 + a
  | .stp a b n off => 0xad000000 + off*32768 + b*1024 + n*32 + a
  | .bne k => 0x54000001 + (0x80000-k)*32
  | .ret => 0xd65f03c0

def Insn.valid : Insn → Bool
  | .movz d k => d < 31 && k < 65536
  | .add d n k | .subs d n k => d < 31 && n < 31 && k < 4096
  | .plus d n m => d < 31 && n < 31 && m < 31
  | .ldp a b n off => a < 32 && b < 32 && a != b && n < 31 && off < 64
  | .ushll d n k | .ushll2 d n k => d < 32 && n < 32 && k < 8
  | .str a n off => a < 32 && n < 31 && off < 4096
  | .stp a b n off => a < 32 && b < 32 && n < 31 && off < 64
  | .bne k => 0 < k && k ≤ 0x40000
  | .ret => true

def bytes (image : List Insn) :=
  (image.map Insn.word).flatMap fun w => [w%256,w/256%256,w/65536%256,w/16777216]

private def guess (w : Nat) : Insn :=
  let d := w % 32
  let n := w / 32 % 32
  let b := w / 1024 % 32
  let k := w / 1024 % 4096
  let off := w / 32768 % 128
  let shift := w / 65536 % 8
  if w / 0x200000 = 0x294 then .movz d (w / 32 % 65536)
  else if w / 0x400000 = 0x244 then .add d n k
  else if w / 0x200000 = 0x458 then .plus d n (w / 65536 % 32)
  else if w / 0x400000 = 0x1c4 then .subs d n k
  else if w / 0x400000 = 0x2b5 then .ldp d b n off
  else if w / 0x80000 = 0x5e1 then .ushll d n shift
  else if w / 0x80000 = 0xde1 then .ushll2 d n shift
  else if w / 0x400000 = 0xf6 then .str d n k
  else if w / 0x400000 = 0x2b4 then .stp d b n off
  else if w / 0x1000000 = 0x54 then .bne (0x80000 - w / 32 % 0x80000)
  else .ret

/-- Accept a word only if the sublanguage encodes back to it. -/
def decode (w : Nat) : Option Insn :=
  let i := guess w
  if i.valid ∧ i.word = w then some i else none

theorem decode_word {i : Insn} (ok : i.valid) : decode i.word = some i := by
  have same (w : Nat) (e : w = i.word) : guess w = i := by
    cases i <;>
      simp only [Insn.valid,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,ne_eq] at ok <;>
      simp only [Insn.word] at e <;>
      simp (disch := omega) only [guess,if_pos,if_neg] <;>
      first | rfl | (congr <;> omega)
  simp [decode,same _ rfl,ok]

/-- Eight bytes become little-endian halfwords, each shifted left. -/
def shove (value : Memory) (first shift : Nat) : Memory :=
  fun i => if i < 16 then
    BitVec.ofNat 8 (2^shift * (value (first+i/2)).toNat / 256^(i%2)) else 0

def eval (s : Extend.State) : Insn → Extend.State
  | .movz d k => {s with reg := s.reg.setX d (BitVec.ofNat 64 k)}
  | .add d n k => {s with reg := s.reg.setX d (BitVec.ofNat 64 (s.reg.num n + k))}
  | .plus d n m => {s with reg := s.reg.setX d (BitVec.ofNat 64 (s.reg.num n + s.reg.num m))}
  | .subs d n k =>
    let w := (2^32 + s.reg.num n % 2^32 - k) % 2^32
    {s with reg := {s.reg.setX d (BitVec.ofNat 64 w) with
      carry := decide (k ≤ s.reg.num n % 2^32), z := w == 0}}
  | .ldp a b n off =>
    let base := s.reg.num n + 16*off
    {s with reg := (s.reg.setV a (qload s.mem base 16)).setV b (qload s.mem (base+16) 16)}
  | .ushll d n k => {s with reg := s.reg.setV d (shove (s.reg.v n) 0 k)}
  | .ushll2 d n k => {s with reg := s.reg.setV d (shove (s.reg.v n) 8 k)}
  | .str a n off => {s with mem := write s.mem (s.reg.num n + 16*off) 16 (s.reg.v a)}
  | .stp a b n off =>
    let base := s.reg.num n + 16*off
    {s with mem := write (write s.mem base 16 (s.reg.v a)) (base+16) 16 (s.reg.v b)}
  | .bne _ | .ret => s

theorem _root_.Accelerando.AArch64.Stencil.File.num_setX (f : File) (d j : Nat) (w : BitVec 64) :
    (f.setX d w).num j = if j = d then w.toNat else f.num j := by
  by_cases same : j = d <;> simp [File.num,File.setX,same]

def next (s : Extend.State) (pc : Nat) : Insn → Nat
  | .bne k => if s.reg.z then pc+1 else pc-k
  | _ => pc+1

/-- The bytes a caller lets the routine read and write. -/
structure Rights where
  read : Nat → Prop
  write : Nat → Prop

def permits (r : Rights) (s : Extend.State) : Insn → Prop
  | .ldp _ _ n off => ∀ i < 32, r.read (s.reg.num n + 16*off + i)
  | .str _ n off => ∀ i < 16, r.write (s.reg.num n + 16*off + i)
  | .stp _ _ n off => ∀ i < 32, r.write (s.reg.num n + 16*off + i)
  | _ => True

def cpu (r : Rights) : ISA.Cursor Insn Extend.State := ⟨.ret,next,permits r,eval⟩

def decoder (r : Rights) : Decoder Insn := ⟨cpu r,bytes,Insn.valid⟩

def straight : Insn → Bool
  | .bne _ | .ret => false
  | _ => true

theorem regular {r : Rights} (i : Insn) (ok : straight i) (s : Extend.State) (j : Nat) :
    i ≠ (cpu r).ret ∧ (cpu r).next s j i = j+1 := by
  cases i <;> simp [cpu,next,straight] at ok ⊢

def Insn.scratch : Insn → Bool
  | .movz d _ | .add d .. | .plus d .. | .subs d .. => d ≤ 17
  | .ldp a b .. => Stencil.vectorScratch a && Stencil.vectorScratch b
  | .ushll d .. | .ushll2 d .. => Stencil.vectorScratch d
  | _ => true

theorem keeps {i : Insn} (ok : i.scratch) (s : Extend.State) :
    Stencil.Keeps s.reg (eval s i).reg := by
  cases i <;> constructor
  all_goals
    intros
    simp [Insn.scratch,Stencil.vectorScratch,eval,File.setX,File.setV] at ok ⊢
    all_goals repeat' first | rfl | omega | split

/-- A pair is two transfers in register order. -/
def Insn.ops : Insn → List (Op Reg)
  | .movz d _ => [⟨.integer,[],[x d]⟩]
  | .add d n _ => [⟨.integer,[x n],[x d]⟩]
  | .plus d n m => [⟨.integer,[x n,x m],[x d]⟩]
  | .subs d n _ => [⟨.integer,[x n],[x d,flags]⟩]
  | .ldp a b n _ => [⟨.wide,[x n],[v a]⟩,⟨.wide,[x n],[v b]⟩]
  | .ushll d n _ | .ushll2 d n _ => [⟨.vector,[v n],[v d]⟩]
  | .str a n _ => [⟨.spill,[x n,v a],[]⟩]
  | .stp a b n _ => [⟨.spill,[x n,v a],[]⟩,⟨.spill,[x n,v b],[]⟩]
  | .bne _ => [⟨.jump,[flags],[]⟩]
  | .ret => [⟨.jump,[x 30],[]⟩]

def price (code : List Insn) := code.flatMap Insn.ops

theorem price_append (a b : List Insn) : price (a ++ b) = price a ++ price b :=
  List.flatMap_append

end Accelerando.AArch64.Shove
