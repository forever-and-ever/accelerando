import Accelerando.ISA.Cursor
import Accelerando.ISA.X86.Packed
import Accelerando.ISA.X86.Slice
import Accelerando.ISA.X86.Vex

namespace Accelerando.X86.Vex
open SysV ISA
open Block (CPU put vector)

abbrev Bank := List Lanes.Vector

structure State where
  cpu : CPU
  mem : Memory

def enter (s : Slice.Entry) : State := ⟨Block.initial s.regs,s.data⟩

def gpr (s : CPU) (i : Nat) := (s.g i).toNat

def Addr.top (a : Addr) (s : CPU) :=
  gpr s a.base + (a.index.map (gpr s)).getD 0 + a.disp.toNat

def Addr.value (a : Addr) (s : CPU) := a.top s - (-a.disp).toNat

/-- Require representable effective addresses on this witness. -/
def Addr.Live (a : Addr) (s : CPU) :=
  (-a.disp).toNat ≤ a.top s ∧ a.value s < 2^64

def Cond.holds (s : CPU) : Cond → Bool
  | .below => s.carry.getD false
  | .atLeast => !(s.carry.getD false)
  | .equal => s.zero
  | .above => !(s.carry.getD false) && !s.zero

def Binary.apply (x y : Lanes.Vector) : Binary → Lanes.Vector
  | .band => Packed.mask x y
  | .bor => Packed.union x y
  | .bxor => Packed.toggle x y
  | .subs => Lanes.saturate x y
  | .avg => Packed.average x y
  | .high => Packed.maximum x y
  | .above => Packed.greater x y
  | .plus => Packed.add x y
  | .shuffle => Block.shuffle x y

def test (s : CPU) (a b : Nat) : CPU :=
  {s with zero := decide (a = b),carry := some (decide (a < b))}

def copy (s : CPU) :=
  put (put (put s 7 (s.g 7 + s.g 1)) 6 (s.g 6 + s.g 1)) 1 0

def wipe (s : CPU) :=
  {s with v := fun i j => if i < 16 ∧ 16 ≤ j then 0 else s.v i j}

def registers (literals : Bank) (m : Memory) (s : CPU) : Op → CPU
  | .zero r => {put s r 0 with zero := true,carry := some false}
  | .imm d n => put s d (BitVec.ofNat 64 n)
  | .mov d a => put s d (s.g a)
  | .lea d a => put s d (BitVec.ofNat 64 (a.value s))
  | .add d n => Block.arithmetic s d false (BitVec.ofNat 64 n)
  | .sub d n => Block.arithmetic s d true (BitVec.ofNat 64 n)
  | .diff d a => Block.arithmetic s d true (s.g a)
  | .shl d n =>
    let z := BitVec.ofNat 64 (gpr s d * 2^n)
    {put s d z with zero := z == 0, carry := some ((s.g d).getLsbD (64-n))}
  | .shr d n =>
    let z := BitVec.ofNat 64 (gpr s d / 2^n)
    {put s d z with zero := z == 0, carry := some ((s.g d).getLsbD (n-1))}
  | .cmp a b => test s (gpr s a) (gpr s b)
  | .cmpImm a n => test s (gpr s a) n
  | .cmov c d a => put s d (if c.holds s then s.g a else s.g d)
  | .movsb => copy s
  | .load d a => vector s d (Block.read32 m (a.value s))
  | .literal d k => vector s d (literals[k]?.getD (Packed.fill 0))
  | .subtract d a k =>
    vector s d (Lanes.saturate (s.v a) (literals[k]?.getD (Packed.fill 0)))
  | .binary k d a b => vector s d (k.apply (s.v a) (s.v b))
  | .memory k d a b => vector s d (k.apply (s.v a) (Block.read32 m (b.value s)))
  | .permute d a b n => vector s d (Packed.permute (s.v a) (s.v b) n)
  | .align d a b n => vector s d (Packed.align (s.v a) (s.v b) n)
  | .right d a n => vector s d (Packed.right (s.v a) n)
  | .signs d r => put s d ((Block.signs (s.v r)).setWidth 64)
  | .test r => {s with zero := decide (Packed.Clear (s.v r)),carry := some true}
  | .sete => put s 0 (BitVec.ofNat 64 (gpr s 0 / 256 * 256 + s.zero.toNat))
  | .vzu => wipe s
  | .store .. | .branch .. | .hint .. | .ret => s

def patch (m : Memory) (a n : Nat) (x : Memory) : Memory :=
  fun i => if a ≤ i ∧ i < a+n then x (i-a) else m i

def store (s : State) : Op → Memory
  | .store a r => patch s.mem (a.value s.cpu) 32 (s.cpu.v r)
  | .movsb => patch s.mem (gpr s.cpu 7) (gpr s.cpu 1) (fun i => s.mem (gpr s.cpu 6+i))
  | _ => s.mem

def step (literals : Bank) (s : State) (op : Op) : State :=
  ⟨registers literals s.mem s.cpu op,store s op⟩

def jump (s : State) (pc : Nat) : Op → Nat
  | .branch c dst _ => if c.holds s.cpu then dst else pc+1
  | _ => pc+1

def scratch (e : Slice.Entry) := (sp e.regs).toNat - 128

def Private (e : Slice.Entry) (a n : Nat) :=
  scratch e ≤ a ∧ a+n ≤ (sp e.regs).toNat

def Input (e : Slice.Entry) (a n : Nat) :=
  Slice.base e ≤ a ∧ a+n ≤ Slice.base e + Slice.size e

def Read (e : Slice.Entry) (s : CPU) (a : Addr) (n : Nat) :=
  a.Live s ∧ (Input e (a.value s) n ∨ Private e (a.value s) n)

def permits (e : Slice.Entry) (s : State) : Op → Prop
  | .load _ a | .memory _ _ _ a => Read e s.cpu a 32
  | .hint a => Read e s.cpu a 1
  | .lea _ a => a.Live s.cpu
  | .store a _ => a.Live s.cpu ∧ Private e (a.value s.cpu) 32
  | .movsb =>
    let r := s.cpu
    let n := gpr r 1
    let x := gpr r 6
    let y := gpr r 7
    e.regs.df = false ∧ Input e x n ∧ Private e y n ∧
      (n = 0 ∨ x+n ≤ y ∨ y+n ≤ x)
  | .branch .. | .cmov .. => s.cpu.carry.isSome
  | _ => True

def cursor (e : Slice.Entry) (bank : Bank) : Cursor Op State :=
  ⟨.ret,jump,permits e,step bank⟩

def linear : Op → Bool
  | .branch .. | .ret => false
  | _ => true

theorem straight (e : Slice.Entry) (bank : Bank) (op : Op) (ok : linear op) (s : State)
    (pc : Nat) : op ≠ (cursor e bank).ret ∧ (cursor e bank).next s pc op = pc+1 := by
  cases op <;> simp [cursor,linear,jump] at *

/-- Report the effective address at issue, not the value of the pointer
    after the operation. Literals and the link have distinguished forms. -/
inductive Touch where
  | none
  | fetch (a : Nat)
  | read (a : Nat)
  | write (a : Nat)
  | copy (src dst n : Nat)
  deriving DecidableEq, Repr

structure Event where
  op : Op
  touch : Touch := .none
  deriving DecidableEq, Repr

def observe (s : State) (op : Op) : Event :=
  ⟨op,match op with
  | .hint a => .fetch (a.value s.cpu)
  | .load _ a | .memory _ _ _ a => .read (a.value s.cpu)
  | .store a _ => .write (a.value s.cpu)
  | .movsb => .copy (gpr s.cpu 6) (gpr s.cpu 7) (gpr s.cpu 1)
  | _ => .none⟩

end Accelerando.X86.Vex
