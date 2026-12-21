import Accelerando.Results.Crucible.Cursor
import Accelerando.ISA.Countdown

namespace Accelerando.Crucible
open Widen (Slice Mode contract)
open AArch64 (Memory)
open AArch64.Extend
open AArch64.Stencil (initial returned)
open AArch64.Tile (Entry)

variable (x : Slice) {g t : Nat}

/-- After the last lap SUBS wraps and clears carry. At that point
    the count is dead; specify it only if a lap remains. -/
private def left (old : Memory) (g j : Nat) (s : State) :=
  ∃ i n, i+j*amount x.mode g = x.n ∧ (0 < j → n = (j-1)*amount x.mode g) ∧
    At x old n i 0 s

theorem machine (fit : Fit x g t) (s : Entry) (legal : (contract x).pre s) :
    ∃ u, x.bank.Runs (image x.mode g) ⟨initial s.regs,s.data⟩ (trace x.mode g t) u ∧
      (contract x).post s ⟨returned s.regs u.reg,u.mem⟩ := by
  obtain ⟨p,n,d⟩ := legal.2
  have ok := sound x.mode g fit.range
  obtain ⟨safe,init⟩ := opening x fit ⟨initial s.regs,s.data⟩ p n d rfl rfl
  have start : left x s.data g t ((setup x.mode g).foldl eval ⟨initial s.regs,s.data⟩) :=
    ⟨0,_,by rw [Nat.zero_add,fit.total],fun _ => rfl,init⟩
  suffices ∃ u, x.bank.Runs (image x.mode g) ⟨initial s.regs,s.data⟩
      (trace x.mode g t) u ∧ left x s.data g 0 u by
    obtain ⟨u,ran,i,_,extent,_,done⟩ := this
    simp only [Nat.zero_mul,Nat.add_zero] at extent
    have out := done.wrote
    rw [Nat.zero_mul,Nat.add_zero,extent] at out
    exact ⟨_,ran,(restores ran ok.2.1).restores,out⟩
  apply ISA.Cursor.countdown (c:=x.bank) (test:=subtract x.mode g) (jump:=back g)
    regular ok.2.2.1 ok.2.2.2 rfl (by simp [Slice.bank,cpu,ret,back]) fit.trips
    (left x s.data g) ⟨safe,start⟩
  intro j a past
  obtain ⟨i,n,room,c,live⟩ := past
  have eq : n = j*amount x.mode g := by simpa using c (Nat.succ_pos _)
  subst n
  rw [Nat.succ_mul] at room
  obtain ⟨valid,h⟩ := body x g (by omega) _ live
  obtain ⟨done,again⟩ := x.decrease s.data _ _ _ (amount x.mode g) h
  refine ⟨valid,trivial,trivial,⟨_,_,?_,?_,done⟩,?_⟩
  · omega
  · intro more
    rw [Nat.sub_mul,Nat.one_mul]
    have bound : j*amount x.mode g < 2^64 := by rw [← live.count];exact (a.reg.x 1).isLt
    have := Nat.le_mul_of_pos_left (amount x.mode g) more
    omega
  have step := Nat.mul_pos fit.stepped (Nat.mul_pos (by decide : 0 < 8) x.mode.l)
  change 0 < amount x.mode g at step
  change (eval _ (subtract x.mode g)).reg.carry = true ↔ _ at again
  simp only [Slice.bank,cpu] at again ⊢
  simp only [back,next,AArch64.Stencil.Insn.next,again,frame_size]
  by_cases last : j = 0
  · rw [if_pos last,last,Nat.zero_mul,if_neg (by omega)]
  rw [if_neg last,if_pos (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero last))]
  omega

end Accelerando.Crucible
