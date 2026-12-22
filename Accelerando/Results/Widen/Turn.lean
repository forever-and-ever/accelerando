import Accelerando.Results.Widen.Open

namespace Accelerando.Widen.Slice
open AArch64.Extend
open AArch64.Stencil (File)
open AArch64 (Memory)

variable (x : Slice) (old : Memory)

theorem decrease (s : State) (i n step : Nat) {tail : Option Nat}
    (h : x.Stripe old n i 0 tail 0 s) :
    let t := eval s (.core (.subs 1 1 step))
    x.Stripe old ((2^64+n-step)%2^64) i 0 tail 0 t ∧
      (t.reg.carry = true ↔ step ≤ n) := by
  refine ⟨⟨h.base,h.pointer,?_,?_,h.full,h.last,h.alignment,h.wrote⟩,?_⟩
  · have v := h.count
    unfold File.num at v
    simp [eval,AArch64.Stencil.step,File.setX,File.num,v]
  · rintro (_|k) hk
    · simp [index]
    simpa [index,eval,AArch64.Stencil.step,File.num,File.setX] using h.offsets (k+1) hk
  simp [eval,AArch64.Stencil.step,h.count]

private theorem branch (s : State) :
    x.bank.Path (image x.mode) 36 s [.core (.again 15)] (if s.reg.carry then 21 else 37) s := by
  have ran := ISA.Cursor.Path.one (c:=x.bank) (pc:=36) (i:=.core (.again 15)) (s:=s)
    (image:=image x.mode) rfl (by simp [bank,cpu,ret]) trivial
  exact ran

theorem loop (k i : Nat) (s : State) (start : x.Ready old (x.debt k) i s)
    (room : i+(k+1)*(8*x.mode.lanes) ≤ x.n) :
    ∃ t, x.bank.Path (image x.mode) 21 s
      (List.replicate (k+1) (turn x.mode)).flatten 37 t ∧
      x.Ready old x.residue (i+(k+1)*(8*x.mode.lanes)) t := by
  induction k generalizing i s
  all_goals
    rw [Nat.succ_mul] at room
    obtain ⟨ok,atEnd⟩ := x.eightStep (by omega) start.alignment _ start
    have raw := walk (img:=image x.mode) (pc:=21) (by constructor <;> rfl) ok
    have next := ISA.Cursor.Path.advance (i:=Insn.core (.subs 1 1 (8*x.mode.lanes))) raw rfl
      (by simp [cpu,ret]) trivial
    obtain ⟨sub,carry⟩ := x.decrease old _ _ _ (8*x.mode.lanes) atEnd
    have back := x.branch (eval ((eight x.mode).foldl x.bank.step s) (.core (.subs 1 1 (8*x.mode.lanes))))
    rw [List.replicate_succ,List.flatten_cons]
  case zero =>
    have halt : ¬ 8*x.mode.lanes ≤ x.debt 0 := by
      simpa [debt] using Nat.not_le_of_lt x.piece
    rw [if_neg (mt carry.mp halt)] at back
    refine ⟨eval ((eight x.mode).foldl x.bank.step s) (.core (.subs 1 1 (8*x.mode.lanes))),?_,?_⟩
    · rw [List.replicate_zero,List.flatten_nil,List.append_nil]
      exact next.thenDo back
    have low : 2^64+x.tail-8*x.mode.lanes < 2^64 := by have := x.piece; omega
    rw [show x.debt 0 = x.tail by simp [debt],Nat.mod_eq_of_lt low] at sub
    simpa only [Nat.zero_add,Nat.one_mul,residue] using sub
  case succ k ih =>
    have taken : 8*x.mode.lanes ≤ x.debt (k+1) := by rw [x.debt_step]; omega
    rw [if_pos (carry.mpr taken)] at back
    have lt : x.debt k < 2^64 := by
      have : x.debt (k+1) < 2^64 := by rw [← start.count]; exact (s.reg.x 1).isLt
      rw [x.debt_step] at this
      omega
    rw [show (2^64+x.debt (k+1)-8*x.mode.lanes)%2^64 = x.debt k by
      rw [x.debt_step]; omega] at sub
    obtain ⟨t,rest,last⟩ := ih _ _ sub (by omega)
    refine ⟨t,(next.thenDo back).thenDo rest,?_⟩
    rw [Nat.succ_mul,show i+((k+1)*(8*x.mode.lanes)+8*x.mode.lanes) =
      i+8*x.mode.lanes+(k+1)*(8*x.mode.lanes) by omega]
    exact last

end Accelerando.Widen.Slice
