import Accelerando.Models.V3.Conveyor

namespace Accelerando.AArch64.Stencil

/-- Word offsets for branches; scaled unsigned offsets for loads.
    The predicate instructions are the byte forms. -/
inductive Insn where
  | align (d n : Nat)                 -- AND #−16
  | nibble (d n : Nat)                -- AND #15
  | high (d n : Nat)                  -- AND #0x8080808080808080
  | plus (d n m : Nat)
  | minus (d n m : Nat)
  | add (d n imm : Nat)
  | sub (d n imm : Nat)
  | subs (d n imm : Nat)
  | zero (d : Nat)
  | orX (d n m : Nat)
  | orV (d n m : Nat)
  | whilelo (p m : Nat)               -- XZR as lower bound
  | ld1b (d p n : Nat)                -- zero inactive bytes
  | ldr (d n off : Nat)
  | ldp (d e n off : Nat)
  | again (distance : Nat)            -- B.HS backwards
  | skip (n index distance : Nat)     -- TBZ forwards
  | vl16                              -- PTRUE P0.B, VL16
  | negative                          -- CMPLT P0.B, P0/Z, Z0.B, #0
  | test                              -- CCMP X2, #0, #0, EQ
  | result                            -- CSET W0, EQ
  | ret
  deriving DecidableEq, Repr

def Insn.word : Insn → Nat
  | .align d n => 0x927cec00 + n*32 + d
  | .nibble d n => 0x92400c00 + n*32 + d
  | .high d n => 0x9201c000 + n*32 + d
  | .plus d n m => 0x8b000000 + m*65536 + n*32 + d
  | .minus d n m => 0xcb000000 + m*65536 + n*32 + d
  | .add d n i => 0x91000000 + i*1024 + n*32 + d
  | .sub d n i => 0xd1000000 + i*1024 + n*32 + d
  | .subs d n i => 0xf1000000 + i*1024 + n*32 + d
  | .zero d => 0xaa1f03e0 + d
  | .orX d n m => 0xaa000000 + m*65536 + n*32 + d
  | .orV d n m => 0x4ea01c00 + m*65536 + n*32 + d
  | .whilelo p m => 0x25201fe0 + m*65536 + p
  | .ld1b d p n => 0xa400a000 + p*1024 + n*32 + d
  | .ldr d n off => 0x3dc00000 + off*1024 + n*32 + d
  | .ldp d e n off => 0xa9400000 + off*32768 + e*1024 + n*32 + d
  | .again dist => 0x54000002 + (2^19-dist)*32
  | .skip n i dist => 0x36000000 + i*524288 + dist*32 + n
  | .vl16 => 0x2518e120
  | .negative => 0x25002000
  | .test => 0xfa400840
  | .result => 0x1a9f17e0
  | .ret => 0xd65f03c0

def Insn.valid : Insn → Bool
  | .align d n | .nibble d n | .high d n => d < 31 && n < 31
  | .plus d n m | .minus d n m | .orX d n m => d < 31 && n < 31 && m < 31
  | .add d n i | .sub d n i | .subs d n i => d < 31 && n < 31 && i < 4096
  | .zero d => d < 31
  | .orV d n m => d < 32 && n < 32 && m < 32
  | .whilelo p m => p < 2 && m < 31
  | .ld1b d p n => d < 32 && p < 2 && n < 31
  | .ldr d n i => d < 32 && n < 31 && i < 4096
  | .ldp d e n i => d < 31 && e < 31 && d != e && n < 31 && i < 64
  | .again d => 0 < d && d ≤ 2^18
  | .skip n i d => n < 31 && i < 32 && d < 2^13
  | _ => true

def bytes (image : List Insn) :=
  (image.map Insn.word).flatMap fun w => [w%256,w/256%256,w/65536%256,w/16777216]

abbrev Reg := Fin 67

def x (i : Nat) : Reg := Fin.ofNat _ i
def v (i : Nat) : Reg := Fin.ofNat _ (32+i)
def pred (i : Nat) : Reg := Fin.ofNat _ (64+i)
def flags : Reg := 66

def Insn.op : Insn → V3.Conveyor.Op Reg
  | .align d n | .nibble d n | .high d n | .add d n _ | .sub d n _ =>
      ⟨.integer,[x n],[x d]⟩
  | .plus d n m | .minus d n m | .orX d n m => ⟨.integer,[x n,x m],[x d]⟩
  | .orV d n m => ⟨.vector,[v n,v m],[v d]⟩
  | .subs d n _ => ⟨.integer,[x n],[x d,flags]⟩
  | .zero d => ⟨.integer,[],[x d]⟩
  | .whilelo p m => ⟨.predicate,[x m],[pred p,flags]⟩
  | .ld1b d p n => ⟨.wide,[pred p,x n],[v d]⟩
  | .ldr d n _ => ⟨.wide,[x n],[v d]⟩
  | .ldp d e n _ => ⟨.double,[x n],[x d,x e]⟩
  | .again _ => ⟨.jump,[flags],[]⟩
  | .skip n _ _ => ⟨.jump,[x n],[]⟩
  | .vl16 => ⟨.predicate,[],[pred 0]⟩
  | .negative => ⟨.vector,[pred 0,v 0],[pred 0,flags]⟩
  | .test => ⟨.integer,[x 2,flags],[flags]⟩
  | .result => ⟨.integer,[flags],[x 0]⟩
  | .ret => ⟨.jump,[x 30],[]⟩

end Accelerando.AArch64.Stencil
