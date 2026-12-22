import Accelerando.Results.Widen.Memory

namespace Accelerando.Widen
open AArch64.Extend
open AArch64.Stencil (File)
open AArch64 (Memory)

namespace Slice

def bank (x : Slice) := cpu x.region

/-- The base pointers stay still across the paired writes. Keep the
    logical output position separately until the pointer bumps. -/
structure Stripe (x : Slice) (old : Memory) (biased i j : Nat) (lastMask : Option Nat)
    (offset : Nat) (s : State) : Prop where
  base : s.reg.num 0 = x.input i
  pointer : s.reg.num 2 + 16*offset = x.output i
  count : s.reg.num 1 = biased
  offsets : ∀ k < 8, index s.reg (if k = 0 then none else some (k+2)) = k*x.mode.lanes
  full : s.reg.active 1 = some x.mode.lanes
  last : s.reg.active 0 = lastMask
  alignment : x.output i % 16 = 0
  wrote : s.mem = x.render old (i+j*x.mode.lanes)

abbrev Stage (x : Slice) (old : Memory) (biased i j : Nat) :=
  x.Stripe old biased i j (some x.last) 0

abbrev Ready (x : Slice) (old : Memory) (biased i : Nat) := x.Stage old biased i 0

variable (x : Slice) {old : Memory} {count i j n : Nat}

private theorem indexV (s : File) (r : Nat) (v : Memory) (k : Option Nat) :
    index (s.setV r v) k = index s k := by cases k <;> rfl

private theorem baseV (s : File) (r : Nat) (v : Memory) (k : Nat) :
    (s.setV r v).num k = s.num k := rfl

private theorem activeV (s : File) (r : Nat) (v : Memory) :
    (s.setV r v).active = s.active := rfl

def tandem (m : Mode) (j off : Nat) :=
  [get m j,get m (j+1),Insn.pair j (j+1) 2 (j+off)]

theorem pairAt (j off : Nat) {tail : Option Nat} (room : i+n*x.mode.lanes ≤ x.n)
    (aligned : x.output i % 16 = 0) (small : n ≤ 8) (live : j+2 ≤ n) :
    x.bank.Block (tandem x.mode j off) (x.Stripe old count i j tail off)
      (x.Stripe old count i (j+2) tail off) := by
  intro s h
  have a := h.offsets j (by omega)
  have b := h.offsets (j+1) (by omega)
  have first := x.row (j:=j) room aligned (by omega)
  have second := x.row (j:=j+1) room aligned (by omega)
  have moved : s.reg.num 2 + 16*(j+off) = x.output i + 16*j := by have := h.pointer; omega
  have offset : x.output i + 16*(j+1) = x.output i + 16*j+16 := by omega
  rw [offset] at second
  constructor
  · simp only [bank,cpu,tandem,get,ISA.Cursor.Safe,permits,eval,indexV,baseV,activeV,h.full,
      a,b,h.base,moved,Nat.mul_assoc]
    simp
    exact ⟨first.1,second.1,first.2,second.2⟩
  have le : i+j*x.mode.lanes ≤ x.n :=
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (show j ≤ n by omega)) _) room
  have l := x.putRow old (j:=j) room (by omega) le
  have r := x.putRow old (j:=j+1) room (by omega) le
  rw [offset] at r
  refine ⟨h.base,h.pointer,h.count,?_,h.full,h.last,aligned,?_⟩
  · intro k hk
    exact h.offsets k hk
  simp only [bank,cpu,tandem,get,List.foldl_cons,List.foldl_nil,eval,indexV,baseV,activeV,
    h.full,a,b,Option.getD_some,h.base,moved,h.wrote,Nat.mul_assoc]
  simp only [File.setV,ite_true,show j ≠ j+1 by omega,ite_false]
  exact (congrArg (fun mem => AArch64.write mem _ _ _) l).trans r

theorem pairStep (j : Nat) (room : i+n*x.mode.lanes ≤ x.n)
    (aligned : x.output i % 16 = 0) (small : n ≤ 8) (live : j+2 ≤ n) :
    x.bank.Block (pair x.mode j) (x.Stage old count i j) (x.Stage old count i (j+2)) :=
  x.pairAt j 0 room aligned small live

theorem singletonStep (room : i+1*x.mode.lanes ≤ x.n) :
    x.bank.Block [get x.mode 0,.write 0 2 0]
      (x.Ready old count i) (x.Stage old count i 1) := by
  intro s h
  have first := x.row room h.alignment (show 0 < 1 by decide)
  simp at first
  have put := x.putRow old room (show 0 < 1 by decide) (k:=i) (by omega)
  simp at put
  constructor
  · simp [bank,cpu,get,ISA.Cursor.Safe,permits,eval,index,baseV,h.full,h.base,h.pointer]
    exact first
  refine ⟨h.base,h.pointer,h.count,?_,h.full,h.last,h.alignment,?_⟩
  · intro k hk; exact h.offsets k hk
  have same : s.mem = x.render old i := by simpa using h.wrote
  simp [bank,cpu,get,eval,index,baseV,h.full,h.base,h.pointer,same]
  exact put

theorem bumpStep (room : i+n*x.mode.lanes ≤ x.n) :
    x.bank.Block (bump x.mode n) (x.Stage old count i n)
      (x.Ready old count (i+n*x.mode.lanes)) := by
  intro s h
  obtain ⟨lo,hi⟩ := x.bounds room
  rw [x.input_group] at lo
  rw [x.output_group] at hi
  have a := h.base
  have b : s.reg.num 2 = x.output i := h.pointer
  unfold File.num at a b
  refine ⟨⟨trivial,trivial,trivial⟩,?_,?_,h.count,?_,h.full,h.last,?_,?_⟩
  · simp [bank,cpu,bump,eval,AArch64.Stencil.step,File.num,File.setX,a,
      Nat.mod_eq_of_lt lo,x.input_group]
  · simp [bank,cpu,bump,eval,AArch64.Stencil.step,File.num,File.setX,b,
      Nat.mod_eq_of_lt hi,x.output_group]
  · rintro (_|k) hk
    · simp [index]
    have e := h.offsets (k+1) hk
    simpa [index,bank,cpu,bump,eval,AArch64.Stencil.step,File.num,File.setX] using e
  · rw [x.output_group]; have := h.alignment; omega
  simp only [bank,cpu,bump,List.foldl_cons,List.foldl_nil,eval,AArch64.Stencil.step,
    h.wrote,Nat.zero_mul,Nat.add_zero]

def Full (x : Slice) (old : Memory) (cnt i n : Nat) (z : List Insn) :=
  i+n*x.mode.lanes ≤ x.n → x.output i % 16 = 0 →
    x.bank.Block z (x.Ready old cnt i) (x.Ready old cnt (i+n*x.mode.lanes))

theorem oneStep : x.Full old count i 1 (one x.mode) :=
  fun room _ => (x.singletonStep room).thenDo (x.bumpStep room)

theorem twoStep : x.Full old count i 2 (two x.mode) :=
  fun room aligned => (x.pairStep 0 room aligned (by decide) (by decide)).thenDo (x.bumpStep room)

theorem fourStep : x.Full old count i 4 (four x.mode) := by
  intro live aligned
  exact ((x.pairStep 0 live aligned (by decide) (by decide)).thenDo
    (x.pairStep 2 live aligned (by decide) (by decide))).thenDo (x.bumpStep live)

theorem eightStep : x.Full old count i 8 (eight x.mode) := by
  intro live aligned
  have step := fun j h => x.pairStep (old:=old) (count:=count) j live aligned (by decide) h
  exact ((((step 0 (by decide)).thenDo (step 2 (by decide))).thenDo
    (step 4 (by decide))).thenDo (step 6 (by decide))).thenDo (x.bumpStep live)

end Slice
end Accelerando.Widen
