import Accelerando.Results.Widen.Step
import Accelerando.Results.Widen.Arithmetic

namespace Accelerando.Widen.Slice
open AArch64.Extend
open AArch64.Stencil (File)
open AArch64 (Memory)

variable (x : Slice) (old : Memory)

theorem edgeSafe {i n : Nat} (room : i+n ≤ x.n)
    (aligned : x.output i % 16 + n*x.mode.dst ≤ 16)
    (fit : n ≤ x.mode.lanes) (s : State)
    (base : s.reg.num 0 = x.input i) (ptr : s.reg.num 2 = x.output i)
    (mask : s.reg.active 0 = some n) (data : s.mem = x.render old i) :
    x.bank.Safe s (edge x.mode) ∧
    ((edge x.mode).foldl eval s).mem = x.render old (i+n) := by
  have h := x.safe room aligned
  have origin (r v) : (s.reg.setV r v).num 2 = x.output i := ptr
  have active (r v) : (s.reg.setV r v).active = s.reg.active := rfl
  constructor
  · simp [bank,cpu,ISA.Cursor.Safe,edge,permits,eval,index,base,origin,active,mask,fit]
    exact ⟨h.1,fit,h.2⟩
  simp [edge,eval,index,mask,base,origin,active,data]
  exact x.put old (by omega) room

def prep (m : Mode) : List Insn :=
  [.extract 3 2 m.b (4-m.b),.literal 4 m.lanes,.core (.minus 3 4 3),
   .whilelo 0 3 m.b,.ptrue 1 m.b]

def setup (m : Mode) : List Insn :=
  [.scaled 0 0 3 m.a,.scaled 2 2 3 m.b,.core (.minus 1 1 3),
   .core (.sub 1 1 (8*m.lanes+1)),.literal 3 (1*m.lanes),
   .literal 4 (2*m.lanes),.literal 5 (3*m.lanes),.literal 6 (4*m.lanes),
   .literal 7 (5*m.lanes),.literal 8 (6*m.lanes),.literal 9 (7*m.lanes),
   .low 10 1 (4-m.b),.core (.add 10 10 1),.whilelo 0 10 m.b]

structure Opened (s : State) : Prop where
  p : s.reg.num 0 = x.p
  n : s.reg.num 1 = x.n
  d : s.reg.num 2 = x.d
  head : s.reg.num 3 = x.head
  full : s.reg.active 1 = some x.mode.lanes
  wrote : s.mem = x.render old x.head

theorem peel (s : State) (p : s.reg.num 0 = x.p) (n : s.reg.num 1 = x.n)
    (d : s.reg.num 2 = x.d) (mem : s.mem = old) :
    let z := prep x.mode ++ edge x.mode
    x.bank.Safe s z ∧ x.Opened old (z.foldl eval s) := by
  let r := (prep x.mode).foldl eval s
  let off := x.d/x.mode.dst%x.mode.lanes
  have narrow := x.mode.narrow
  have lt : off < x.mode.lanes := Nat.mod_lt _ x.mode.l
  have A : off%2^64 = off := Nat.mod_eq_of_lt (by omega)
  have B : x.mode.lanes%2^64 = x.mode.lanes := Nat.mod_eq_of_lt (by omega)
  have C : (2^64 + x.mode.lanes - off)%2^64 = x.head := by
    change _ = x.mode.lanes-off
    omega
  have len : min x.mode.lanes x.head = x.head := by have := x.pos; omega
  have start : r.reg.num 3 = x.head := by
    unfold File.num at d ⊢
    change (AArch64.Stencil.File.x r.reg 3).toNat = _
    simp [r,prep,eval,AArch64.Stencil.step,File.num,File.setX,File.setP,d]
    exact (by change (2^64+x.mode.lanes%2^64-off%2^64)%2^64 = x.head; rw [A,B,C])
  have mask : r.reg.active 0 = some x.head := by
    change some (min x.mode.lanes (r.reg.num 3)) = _
    rw [start,len]
  have first : x.output 0 % 16 + x.head*x.mode.dst ≤ 16 := by
    simpa [output] using Nat.le_of_eq x.first
  have edge := x.edgeSafe old (by simpa using x.left : 0+x.head ≤ x.n)
    first x.pos.2.1 r (by simpa [input] using (show r.reg.num 0 = x.p from p))
      (by simpa [output] using (show r.reg.num 2 = x.d from d)) mask
      (by rw [x.empty]; exact mem)
  refine ⟨⟨trivial,trivial,trivial,trivial,trivial,edge.1⟩,p,n,d,start,rfl,?_⟩
  simpa only [List.foldl_append,Nat.zero_add] using edge.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem issue (s : State) (h : x.Opened old s) :
    x.Ready old (x.debt (x.turns-1)) x.head ((setup x.mode).foldl eval s) := by
  obtain ⟨p,n,d,e,full,put⟩ := h
  have a : (x.p+x.head*2^x.mode.a)%2^64 = x.input x.head :=
    Nat.mod_eq_of_lt (x.bounds x.left).1
  have b : (x.d+x.head*2^x.mode.b)%2^64 = x.output x.head :=
    Nat.mod_eq_of_lt (x.bounds x.left).2
  have c : (2^64+x.n-x.head)%2^64 = x.n-x.head := by
    have := x.left; have := x.inRange; omega
  have d' : (2^64+(x.n-x.head)-(8*x.mode.lanes+1))%2^64 = x.debt (x.turns-1) := by
    have := x.bias; have := x.inRange; omega
  have f : (x.debt (x.turns-1) % 2^(4-x.mode.b))%2^64 =
      x.debt (x.turns-1) % x.mode.lanes := by
    have low := Nat.mod_lt (x.debt (x.turns-1)) x.mode.l
    have small := x.mode.narrow
    exact Nat.mod_eq_of_lt (show _ < 2^64 from Nat.lt_of_lt_of_le low (by omega))
  have l := x.pos
  have small := x.mode.narrow
  have g : x.last%2^64 = x.last := Nat.mod_eq_of_lt (by omega)
  have t : min (2^(4-x.mode.b)) x.last = x.last := Nat.min_eq_right l.2.2.2
  have kth (k : Nat) (lt : k < 8) : k*x.mode.lanes%2^64 = k*x.mode.lanes :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul (show k ≤ 8 by omega) small) (by decide))
  unfold setup
  unfold File.num at p n d e
  constructor
  · simp [eval,AArch64.Stencil.step,File.setP,File.setX,File.num,p,e,a]
  · simp [eval,AArch64.Stencil.step,File.setP,File.setX,File.num,d,e,b]
  · simp [eval,AArch64.Stencil.step,File.setP,File.setX,File.num,n,e,c,d']
  · intro k hk
    have addr := kth k hk
    have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact addr | exact (Nat.zero_mul _).symm
  · exact full
  · simp [eval,AArch64.Stencil.step,File.setP,File.setX,File.num,n,e,c,d',f,x.low,g,t]
  · exact x.start
  · rw [Nat.zero_mul,Nat.add_zero]
    exact put

theorem opened (s : State) (p : s.reg.num 0 = x.p) (n : s.reg.num 1 = x.n)
    (d : s.reg.num 2 = x.d) (mem : s.mem = old) :
    ∃ t, x.bank.Path (image x.mode) 0 s (entry x.mode) 21 t ∧
      x.Ready old (x.debt (x.turns-1)) x.head t := by
  have row : ISA.Cursor.Linear straight (image x.mode) 0 (entry x.mode) := by
    constructor <;> rfl
  have ⟨safe,h⟩ := x.peel old s p n d mem
  have whole : entry x.mode = (prep x.mode ++ edge x.mode) ++ setup x.mode := rfl
  have line : x.bank.Safe s (entry x.mode) := by
    rw [whole]
    apply safe.append
    simp only [setup,bank,cpu,ISA.Cursor.Safe,permits,and_self]
  refine ⟨_,walk row line,?_⟩
  rw [whole,List.foldl_append]
  exact x.issue old _ h

end Accelerando.Widen.Slice
