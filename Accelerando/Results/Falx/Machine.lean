import Accelerando.ISA.Countdown
import Accelerando.Results.Falx.Wave

namespace Accelerando.Falx
open Widen (Slice contract)
open AArch64 (Memory)
open AArch64.Scalable
open AArch64.Extend (State)
open AArch64.Stencil (initial returned File)
open AArch64.Tile (Entry)

variable (x : Slice) (l : Length) {k t : Nat}

private theorem opening (h : Fit x l k t) (s : State)
    (p : s.reg.num 0 = x.p) (n : s.reg.num 1 = x.n) (d : s.reg.num 2 = x.d) :
    (bank x l).Safe s (setup x.mode k) ∧
    At x l s.mem x.n (amount l x.mode k) 0 ((setup x.mode k).foldl (bank x l).step s) := by
  have step : amount l x.mode k < 2^64 := by
    have b := Nat.le_mul_of_pos_left (amount l x.mode k) h.trips
    rw [← h.total] at b
    exact Nat.lt_of_le_of_lt b x.inRange
  have bound : span l x.mode < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) step
  have a : s.reg.num 0 = x.input 0 := by simpa [Slice.input] using p
  have b : s.reg.num 2 = x.output 0 := by simpa [Slice.output] using d
  have align : x.output 0 % 16 = 0 := by simpa [Slice.output] using h.base
  have init := (x.empty s.mem).symm
  by_cases zero : k = 0
  · rw [setup,if_pos zero]
    refine ⟨⟨trivial,trivial,trivial⟩,⟨a,b,n,?_,rfl,align⟩,init⟩
    rw [amount,zero,Nat.pow_zero,Nat.one_mul]
    exact Nat.mod_eq_of_lt bound
  rw [setup,if_neg zero]
  refine ⟨⟨trivial,trivial,trivial,trivial⟩,⟨a,b,n,?_,rfl,align⟩,init⟩
  change ((span l x.mode % 2^64)*2^k)%2^64 = _
  rw [Nat.mod_eq_of_lt bound,Nat.mul_comm]
  exact Nat.mod_eq_of_lt step

def Remaining (old : Memory) (k j : Nat) (s : State) :=
  ∃ i, i+j*amount l x.mode k = x.n ∧
    At x l old (j*amount l x.mode k) (amount l x.mode k) i s

private theorem tested {old : Memory} {j i : Nat} {s : State}
    (h : At x l old ((j+1)*amount l x.mode k) (amount l x.mode k) i s) :
    let z := eval l s .sub
    At x l old (j*amount l x.mode k) (amount l x.mode k) i z ∧ (z.reg.z = true ↔ j = 0) := by
  have step : 0 < amount l x.mode k := Nat.mul_pos (Nat.pow_pos (by decide))
    (Nat.mul_pos (by decide) (Nat.mul_pos l.positive x.mode.l))
  have small : (j+1)*amount l x.mode k < 2^64 := by rw [← h.count]; exact (s.reg.x 1).isLt
  have eq : (eval l s .sub).reg.num 1 = j*amount l x.mode k := by
    change (2^64+s.reg.num 1-s.reg.num 3)%2^64 = _
    rw [h.count,h.stride,Nat.succ_mul]
    rw [Nat.succ_mul] at small
    omega
  refine ⟨⟨⟨h.source,h.dest,eq,h.stride,h.full,h.aligned⟩,h.wrote⟩,?_⟩
  change ((eval l s .sub).reg.x 1 == 0) = true ↔ _
  rw [beq_iff_eq,← BitVec.toNat_inj]
  change (eval l s .sub).reg.num 1 = 0 ↔ _
  simp [eq,Nat.mul_eq_zero,Nat.ne_of_gt step]

theorem machine (h : Fit x l k t) (s : Entry) (legal : (contract x).pre s) :
    ∃ u, (bank x l).Runs (image x.mode k) ⟨initial s.regs,s.data⟩ (trace x.mode k t) u ∧
      (contract x).post s ⟨returned s.regs u.reg,u.mem⟩ := by
  obtain ⟨p,n,d⟩ := legal.2
  have ok := sound x.mode k h.shift
  obtain ⟨safe,init⟩ := opening x l h ⟨initial s.regs,s.data⟩ p n d
  let inv := Remaining x l s.data k
  have start : inv t ((setup x.mode k).foldl (bank x l).step ⟨initial s.regs,s.data⟩) :=
    ⟨0,by rw [Nat.zero_add,← h.total],by rw [← h.total];exact init⟩
  suffices ∃ u, (bank x l).Runs (image x.mode k) ⟨initial s.regs,s.data⟩
      (trace x.mode k t) u ∧ inv 0 u by
    obtain ⟨u,ran,i,extent,done⟩ := this
    simp only [Nat.zero_mul,Nat.add_zero] at extent
    have frame := (decoder l x.region).preserves ran (fun i hi => keeps l (List.all_eq_true.mp ok.1 i hi))
    exact ⟨_,ran,frame.restores,by rw [← extent];exact done.wrote⟩
  apply ISA.Cursor.countdown (c:=bank x l) (test:=.sub) (jump:=back k) regular
    ok.2.1 ok.2.2 rfl (by simp [back,bank,cpu]) h.trips inv ⟨safe,start⟩
  intro j a past
  obtain ⟨i,left,live⟩ := past
  rw [Nat.succ_mul] at left
  obtain ⟨valid,done⟩ := unroll x l (2^k) (by change i+amount l x.mode k ≤ x.n;omega) _ live
  obtain ⟨ready,zero⟩ := tested x l done
  refine ⟨valid,trivial,trivial,⟨_,by change i+amount l x.mode k+j*amount l x.mode k=x.n;omega,
    ready⟩,?_⟩
  simp only [bank,cpu] at zero ⊢
  simp only [back,next,zero,sweep_size]
  split <;> omega

def function (x : Slice) (l : Length) (k : Nat) :=
  (decoder l x.region).routine (List.map Insn.op) (image x.mode k)

theorem correct (h : Fit x l k t) :
    Uniform (function x l k (program x.mode k)) (contract x) ((trace x.mode k t).map Insn.op) := by
  apply (decoder l x.region).realize (sound _ k h.shift).1
  intro s legal
  obtain ⟨_,ran,z⟩ := machine x l h s legal
  exact ⟨_,_,ran,rfl,z⟩

end Accelerando.Falx
