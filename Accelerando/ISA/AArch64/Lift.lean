import Accelerando.Specs.Widening
import Accelerando.ISA.AArch64.Extend

namespace Accelerando.AArch64.Extend
open Widen (Mode)
open Stencil (File)

structure State where
  reg : File
  mem : Memory

def index (s : File) (i : Option Nat) :=
  match i with
  | none => 0
  | some r => s.num r

export Widen (load)

def eval (s : State) : Insn → State
  | .core i => {s with reg := Stencil.step s.mem s.reg i}
  | .literal d k => {s with reg := s.reg.setX d (BitVec.ofNat 64 k)}
  | .extract d n lo len =>
    {s with reg := s.reg.setX d (BitVec.ofNat 64 (s.reg.num n / 2^lo % 2^len))}
  | .low d n bits => {s with reg := s.reg.setX d (BitVec.ofNat 64 (s.reg.num n % 2^bits))}
  | .scaled d n m shift =>
    {s with reg := s.reg.setX d (BitVec.ofNat 64 (s.reg.num n + s.reg.num m * 2^shift))}
  | .whilelo p n b =>
    let len := 2^(4-b)
    let count := min len (s.reg.num n)
    {s with reg := {s.reg.setP p (some count) with carry := decide (count < len), z := count == 0}}
  | .ptrue p b => {s with reg := s.reg.setP p (some (2^(4-b)))}
  | .load m d p base k =>
    let a := s.reg.num base + index s.reg k * m.src
    {s with reg := s.reg.setV d (load m s.mem a ((s.reg.active p).getD 0))}
  | .masked d p base b =>
    {s with mem := write s.mem (s.reg.num base) ((s.reg.active p).getD 0 * 2^b) (s.reg.v d)}
  | .write d base i =>
    {s with mem := write s.mem (s.reg.num base + 16*i) 16 (s.reg.v d)}
  | .pair d e base i =>
    let a := s.reg.num base + 16*i
    {s with mem := write (write s.mem a 16 (s.reg.v d)) (a+16) 16 (s.reg.v e)}

def next (s : State) (pc : Nat) : Insn → Nat
  | .core i => i.next s.reg pc
  | _ => pc+1

structure Region where
  src : Nat
  dst : Nat
  limit : Nat
  stop : Nat

def Region.read (r : Region) (a n : Nat) := r.src ≤ a ∧ a+n ≤ r.limit
def Region.put (r : Region) (a n : Nat) :=
  r.dst ≤ a ∧ a+n ≤ r.stop ∧ a%16+n ≤ 16

def permits (r : Region) (s : State) : Insn → Prop
  | .load m _ p base k => ∃ count, s.reg.active p = some count ∧ count ≤ m.lanes ∧
      r.read (s.reg.num base + index s.reg k * m.src) (count*m.src)
  | .masked _ p base b => ∃ count, s.reg.active p = some count ∧ count ≤ 2^(4-b) ∧
      r.put (s.reg.num base) (count*2^b)
  | .write _ base i => r.put (s.reg.num base + 16*i) 16
  | .pair _ _ base i =>
    let a := s.reg.num base + 16*i
    r.put a 16 ∧ r.put (a+16) 16
  | _ => True

def cpu (r : Region) : ISA.Cursor Insn State := ⟨ret,next,permits r,eval⟩

def straight : Insn → Bool
  | .core i => Stencil.straight i
  | _ => true

theorem regular {r : Region} (i : Insn) (h : straight i) (a : State) (j : Nat) :
    i ≠ (cpu r).ret ∧ (cpu r).next a j i = j+1 := by
  cases i <;> try (simp [ret,cpu,next])
  rename_i i
  cases i <;> simp [straight,Stencil.straight,Stencil.Insn.next] at h ⊢

theorem walk {img ops : List Insn} {r : Region} {pc : Nat} {s : State}
    (row : ISA.Cursor.Linear straight img pc ops) (ok : (cpu r).Safe s ops) :
    (cpu r).Path img pc s ops (pc+ops.length) (ops.foldl eval s) :=
  ISA.Cursor.Linear.run regular row ok

theorem keeps {i : Insn} (ok : i.scratch) (s : State) : Stencil.Keeps s.reg (eval s i).reg := by
  cases i with
  | core i => exact Stencil.Insn.saves ok
  | _ =>
    constructor
    · intro j lo
      simp [Insn.scratch,eval,File.setX,File.setP,File.setV] at ok ⊢
      all_goals repeat' first | rfl | omega | split
    · intro j lo hi
      simp [Insn.scratch,Stencil.vectorScratch,eval,File.setX,File.setP,File.setV] at ok ⊢
      all_goals repeat' first | rfl | omega | split

theorem restores {img ops : List Insn} {r : Region} {s t : State}
    (h : (cpu r).Runs img s ops t) (ok : img.all Insn.scratch) :
    Stencil.Keeps s.reg t.reg := by
  obtain ⟨_,_,ran,_⟩ := h
  have valid (i : Insn) (m : i ∈ img) (a : State) : Stencil.Keeps a.reg (eval a i).reg :=
    keeps (List.all_eq_true.mp ok i m) a
  exact ⟨fun j lo => ran.frame (fun a => a.reg.x j) (fun i m a => (valid i m a).x j lo),
    fun j lo hi => ran.frame (fun a => a.reg.v j) (fun i m a => (valid i m a).v j lo hi)⟩

end Accelerando.AArch64.Extend
