import Accelerando.ISA.X86.Stripes
import Accelerando.ISA.X86.Tail
import Accelerando.Results.Utf8.Machine
import Accelerando.Results.Utf8.Guard
import Accelerando.Specs.Utf8Prefix

namespace Accelerando.Utf8.Guard
open ISA Scan X86 X86.Vex X86.SysV

set_option maxRecDepth 8192

abbrev Leg (e : Slice.Entry) := (cursor e Text.constants).Track observe program
abbrev Trip (e : Slice.Entry) := (cursor e Text.constants).From observe program

variable {e : Slice.Entry} {s : Vex.State} {p n : Nat}

structure Rest (e : Slice.Entry) (s : Vex.State) (p n : Nat) : Prop where
  ptr : gpr s.cpu 7 = p
  count : gpr s.cpu 6 = n
  stack : s.cpu.g 4 = sp e.regs
  pred : s.cpu.pred = fun _ => none
  same : s.mem = e.data
  inside : Input e p n

theorem Rest.whereAt (r : Rest e s p n) : Within (Vex.handoff e s) e := by
  refine ⟨r.stack,rfl,?_⟩
  change Input e (gpr s.cpu 7) (gpr s.cpu 6)
  rw [r.ptr,r.count]
  exact r.inside

theorem Rest.raw (law : LaneLaw) (ok : Legal e) (r : Rest e s p n) :
    ∃ t tr, Trip e 0 s tr t ∧ gpr t.cpu 0 = answer p n e.data ∧
      (128 ≤ n → tr = direct p n) := by
  have space := r.whereAt
  obtain ⟨t,run,result⟩ := executes law _ (space.legal ok rfl)
  refine ⟨_,_,Vex.tail space r.pred (r:=0) rfl run body,?_,?_⟩
  · change gpr t.cpu 0 = answer (gpr s.cpu 7) (gpr s.cpu 6) s.mem at result
    rw [r.ptr,r.count,r.same] at result
    exact result
  intro big
  have loc : Slice.base (Vex.handoff e s) = p := r.ptr
  have count : Slice.size (Vex.handoff e s) = n := r.count
  rw [longTrace (by rw [count]; exact big),loc,count]

theorem Rest.handoff (law : LaneLaw) (ok : Legal e) (r : Rest e s p n) :
    ∃ t tr, Trip e 0 s tr t ∧ gpr t.cpu 0 = answer p n e.data := by
  obtain ⟨t,tr,run,num,_⟩ := r.raw law ok
  exact ⟨t,tr,run,num⟩

def checked (p : Nat) := Braid.row p probe ++ code flag

private theorem Rest.pairs (ok : Legal e) (r : Rest e s p n) (big : 512 ≤ n) :
    ∃ u, Leg e 115 s (Braid.row p probe) 131 u ∧ Braid.Summary s u .bor p 7 := by
  have part : Input e p ((7+1)*64) := ⟨r.inside.1,
    Nat.le_trans (Nat.add_le_add_left big _) r.inside.2⟩
  have fit := Nat.lt_of_le_of_lt part.2 ok.2.2.1
  obtain ⟨safe,seen,summary⟩ := Vex.Braid.execute Text.constants .bor fit part r.ptr
  have start : Cursor.Linear linear program 115 probe := by decide +kernel
  refine ⟨_,⟨probe,start.run (straight e Text.constants) safe,seen⟩,summary⟩

theorem Rest.reads (ok : Legal e) (r : Rest e s p n) (big : 512 ≤ n) :
    ∃ t, Leg e 115 s (checked p) 134 t ∧ Rest e t p n ∧
      t.cpu.carry.isSome ∧ (Cond.above.holds t.cpu = false ↔ Seven e.data p 512) := by
  obtain ⟨u,enter,summary⟩ := r.pairs ok big
  have finish : Cursor.Linear linear program 131 flag := by decide +kernel
  have leave : Leg e 131 u (code flag) 134 (act u flag) :=
    (finish.run (straight e Text.constants) (show Safe e u flag from
      ⟨trivial,trivial,trivial,trivial⟩)).track
  have g (i : Nat) : u.cpu.g i = s.cpu.g i := congrFun summary.fixed i
  have rest : Rest e u p n := by
    refine ⟨?_,?_,(g 4).trans r.stack,summary.pred.trans r.pred,summary.same.trans r.same,r.inside⟩
    · simpa only [gpr,g] using r.ptr
    simpa only [gpr,g] using r.count
  refine ⟨_,enter.link leave,⟨rest.ptr,rest.count,rest.stack,rest.pred,rest.same,rest.inside⟩,rfl,?_⟩
  let value := ((Block.signs (Packed.union (u.cpu.v 0) (u.cpu.v 1))).setWidth 64).toNat
  change (!decide (value < 0) && !decide (value = 0)) = false ↔ _
  simp only [Nat.not_lt_zero,decide_false,Bool.not_false,Bool.true_and,
    Bool.not_eq_false',decide_eq_true_eq]
  unfold value
  rw [summary.even,summary.odd,r.same,Block.signs_zero]
  exact Packed.both e.data p 7

end Accelerando.Utf8.Guard
