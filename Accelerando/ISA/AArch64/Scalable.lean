import Accelerando.ISA.AArch64.Routine

namespace Accelerando.AArch64.Scalable
open Widen (Mode)
open Stencil (File Reg x v pred flags)
open Extend (Region Decoder)
open V3.Conveyor (Op)

/-- SVE uses multiples of 128 bits. The grant is fixed across a call. -/
structure Length where
  sectors : Nat
  positive : 0 < sectors
  fits : sectors ≤ 16

namespace Length

def count (l : Length) (b : Nat) := l.sectors * 2^(4-b)
def size (l : Length) := l.sectors * 16

theorem fills (l : Length) (m : Mode) : l.count m.b * m.dst = l.size := by
  change l.sectors * m.lanes * m.dst = _
  rw [Nat.mul_assoc,m.full];rfl

end Length

/-- Witness sublanguage. Loads and stores require a full predicate
    at their element width. The immediate is in memory vectors. -/
inductive Insn where
  | ptrue (b : Nat)
  | count (b : Nat)
  | scale (shift : Nat)
  | load (m : Mode) (d i : Nat)
  | store (b d i : Nat)
  | addvl (d k : Nat)
  | sub
  | back (distance : Nat)
  | ret
  deriving Repr, DecidableEq

def Insn.word : Insn → Nat
  | .ptrue b => 0x2518e3e0 + 2^22*b
  | .count b => 0x0427e3e3 + 2^22*b
  | .scale k => 0xd3400063 + (64-k)*65536 + (63-k)*1024
  | .load m d i => (Extend.Insn.load m d 0 0 none).word + i*65536
  | .store b d i => (Extend.Insn.masked d 0 2 b).word + i*65536
  | .addvl d k => 0x04205000 + d*65536 + k*32 + d
  | .sub => 0xeb030021
  | .back n => 0x54000001 + (2^19-n)*32
  | .ret => 0xd65f03c0

def Insn.valid : Insn → Bool
  | .ptrue b | .count b => b ≤ 3
  | .scale k => 0 < k && k < 64
  | .load _ d i => d < 8 && i < 8
  | .store b d i => b ≤ 3 && d < 8 && i < 8
  | .addvl d k => d < 18 && k < 32
  | .back n => 0 < n && n ≤ 2^18
  | _ => true

def Insn.op : Insn → Op Reg
  | .ptrue _ => ⟨.predicate,[],[pred 0]⟩
  | .count _ => ⟨.integer,[],[x 3]⟩
  | .scale _ => ⟨.integer,[x 3],[x 3]⟩
  | .load _ d _ => ⟨.wide,[pred 0,x 0],[v d]⟩
  | .store _ d _ => ⟨.spill,[v d,x 2,pred 0],[]⟩
  | .addvl d _ => ⟨.integer,[x d],[x d]⟩
  | .sub => ⟨.integer,[x 1,x 3],[x 1,flags]⟩
  | .back _ => ⟨.jump,[flags],[]⟩
  | .ret => ⟨.jump,[x 30],[]⟩

def bytes (image : List Insn) :=
  (image.map Insn.word).flatMap fun w => [w%256,w/256%256,w/65536%256,w/16777216]

def eval (l : Length) (s : Extend.State) : Insn → Extend.State
  | .ptrue b => {s with reg := s.reg.setP 0 (some (l.count b))}
  | .count b => {s with reg := s.reg.setX 3 (BitVec.ofNat 64 (8*l.count b))}
  | .scale k => {s with reg := s.reg.setX 3 (BitVec.ofNat 64 (s.reg.num 3*2^k))}
  | .load m d i =>
    let a := s.reg.num 0 + i*(l.count m.b * m.src)
    {s with reg := s.reg.setV d (Widen.load m s.mem a (l.count m.b))}
  | .store _ d i => {s with mem := write s.mem (s.reg.num 2 + i*l.size) l.size (s.reg.v d)}
  | .addvl d k => {s with reg := s.reg.setX d (BitVec.ofNat 64 (s.reg.num d + k*l.size))}
  | .sub => Extend.eval s (.core (.subs 1 1 (s.reg.num 3)))
  | .back _ | .ret => s

def next (s : Extend.State) (pc : Nat) : Insn → Nat
  | .back n => if s.reg.z then pc+1 else pc-n
  | _ => pc+1

def permits (l : Length) (r : Region) (s : Extend.State) : Insn → Prop
  | .load m _ i =>
    let n := l.count m.b*m.src
    s.reg.active 0 = some (l.count m.b) ∧ r.read (s.reg.num 0+i*n) n
  | .store b _ i =>
    let a := s.reg.num 2+i*l.size
    s.reg.active 0 = some (l.count b) ∧ a%16 = 0 ∧ r.dst ≤ a ∧ a+l.size ≤ r.stop
  | _ => True

def cpu (l : Length) (r : Region) : ISA.Cursor Insn Extend.State := ⟨.ret,next,permits l r,eval l⟩

def decoder (l : Length) (r : Region) : Decoder Insn := ⟨cpu l r,bytes,Insn.valid⟩

def straight : Insn → Bool
  | .back _ | .ret => false
  | _ => true

theorem regular {l : Length} {r : Region} (i : Insn) (ok : straight i) (s : Extend.State) (j : Nat) :
    i ≠ (cpu l r).ret ∧ (cpu l r).next s j i = j+1 := by
  cases i <;> simp [cpu,next,straight] at ok ⊢

theorem keeps {i : Insn} (l : Length) (ok : i.valid) (s : Extend.State) :
    Stencil.Keeps s.reg (eval l s i).reg := by
  cases i <;> constructor
  all_goals
    intros
    simp [Insn.valid,eval,Extend.eval,Stencil.step,File.setX,File.setP,File.setV] at ok ⊢
    all_goals repeat' first | rfl | omega | split

end Accelerando.AArch64.Scalable
