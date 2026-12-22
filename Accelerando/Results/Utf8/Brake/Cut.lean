import Accelerando.Results.Utf8.Brake.Text
import Accelerando.Results.Utf8.Dual.Machine

namespace Accelerando.Utf8.Brake
open X86 X86.Vex X86.Packed X86.SysV ISA Stencil
open Dual (Flow Across ahead next depth)

set_option maxRecDepth 16384
set_option maxHeartbeats 1700000
variable {z : Pitch} {s : Vex.State} {e : Slice.Entry} {d : Buffer e} {i : Nat}

private def steer (s : Vex.State) := step Text.constants s (.cmov .below 2 10)

private structure Half (z : Pitch) (d : Buffer e) (s : Vex.State) (i : Nat) : Prop extends d.Fixed s where
  left : gpr s.cpu 7 = d.ptr+Dual.low i
  right : gpr s.cpu 1 = d.ptr+Dual.high d.n i
  count : gpr s.cpu 6 = 64*(depth d.n-i)
  x : gpr s.cpu 9 = d.ptr+ahead d.n i z
  y : gpr (steer s).cpu 2 = d.ptr+next d.n i z
  flags : s.cpu.carry.isSome
  passed : Clear (s.cpu.v 0) ↔ Dual.surveyed d.bytes d.n i ∧ Band (good d.bytes) (Dual.low i) 32

private theorem zeroed (law : LaneLaw) (h : Flow d s i z) (under : i < depth d.n)
    (clean : Clear (s.cpu.v 0)) :
    ∃ t, Path z e (z.pc+4) s (group (d.ptr+Dual.low i) 0 (fresh z)) (z.pc+21) t ∧ Half z d t i := by
  have limits := Dual.range h.size under z
  have frame := d.fits
  obtain ⟨a,b⟩ := Dual.hints h under
  have x := d.loadAt s h.same h.left (Dual.low i) 0 (by omega) limits.1 (by omega)
  have safe : Safe e s (fresh z) := by
    refine ⟨x.safe 0 (by decide),x.safe 1 (by decide),x.safe 2 (by decide),x.safe 3 (by decide),
      trivial,x.safe 1 (by decide),trivial,trivial,?_,trivial,trivial,trivial,trivial,rfl,
      trivial,trivial,trivial,trivial⟩
    refine ⟨Nat.zero_le _,?_⟩
    change gpr s.cpu 2+64 < 2^64
    rw [h.hint]; omega
  have location : Cursor.Linear linear (program z) (z.pc+4) (fresh z) := by cases z <;> decide +kernel
  have run : Path z e (z.pc+4) s (trace s (fresh z)) (z.pc+21) (act s (fresh z)) :=
    (location.run (straight e Text.constants) safe).track
  rw [show trace s (fresh z) = group (gpr s.cpu 7) 0 (fresh z) from rfl,h.left] at run
  have keep : Frozen [1,6,7] [] (fresh z) := by cases z <;> decide +kernel
  refine ⟨_,run,h.toFixed.through (by cases z <;> decide +kernel),
    (keep.g (by decide : 7 ∈ [1,6,7])).trans h.left,
    (keep.g (by decide : 1 ∈ [1,6,7])).trans h.right,
    (keep.g (by decide : 6 ∈ [1,6,7])).trans h.count,a,b,rfl,?_⟩
  change Clear (signalAt s 0) ↔ _
  rw [x.eval law h.tables limits.1,and_iff_right (h.checked.mp clean)]

private theorem log (s : Vex.State) (k : Nat)
    (sent : gpr s.cpu 9 = gpr s.cpu 7+k) :
    trace s follow = group (gpr s.cpu 7) k follow := by
  have stamp : trace s follow = group (gpr s.cpu 7) 0 (follow.take 6) ++
      ⟨.hint {base := 9},.fetch (gpr s.cpu 9)⟩ :: group (gpr s.cpu 7) 0 (follow.drop 7) := by rfl
  rw [stamp,sent]; rfl

private theorem effects (s : Vex.State) :
    let t := act s follow
    gpr t.cpu 7 = (s.cpu.g 7 + 64).toNat ∧ gpr t.cpu 9 = (s.cpu.g 9 + 64).toNat ∧
    gpr t.cpu 2 = gpr (steer s).cpu 2 ∧
    t.cpu.v 0 = union (s.cpu.v 0) (signalAt s 32) :=
  ⟨rfl,rfl,rfl,rfl⟩

private theorem nextHalf (law : LaneLaw) (big : 32768 ≤ d.n) (h : Half z d s i)
    (under : i < depth d.n) :
    ∃ t, Path z e (z.pc+21) s (group (d.ptr+Dual.low i) (ahead d.n i z-Dual.low i) follow) (z.pc+40) t ∧
      Across d t i z := by
  have limits := Dual.range big under z
  have frame := d.fits
  have y := d.loadAt s h.same h.left (Dual.low i+32) 32 (by omega) (by omega) (by omega)
  have first := y.safe 0 (by decide)
  rw [Int.ofNat_zero,Int.sub_zero] at first
  have safe : Safe e s follow := by
    refine ⟨first,h.flags,y.safe 1 (by decide),y.safe 2 (by decide),
      y.safe 3 (by decide),y.safe 1 (by decide),?_,trivial,trivial,trivial,trivial,
      trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
    apply d.read (Nat.zero_le _) _ (addr:=d.ptr+ahead d.n i z) (by omega) (by omega)
    exact h.x
  have location : Cursor.Linear linear (program z) (z.pc+21) follow := by cases z <;> decide +kernel
  have run : Path z e (z.pc+21) s (trace s follow) (z.pc+40) (act s follow) :=
    (location.run (straight e Text.constants) safe).track
  rw [log s (ahead d.n i z-Dual.low i) (by rw [h.x,h.left]; omega),h.left] at run
  have keep : Frozen [1,6] [] follow := by decide +kernel
  obtain ⟨inc,far,hint,status⟩ := effects s
  refine ⟨_,run,h.toFixed.through (by decide +kernel),?_,
    (keep.g (by decide : 1 ∈ [1,6])).trans h.right,
    (keep.g (by decide : 6 ∈ [1,6])).trans h.count,?_,hint.trans h.y,?_⟩
  · rw [inc]
    exact (plus (b:=64) h.left (by omega)).trans (by unfold Dual.low; omega)
  · intro active
    rw [far]
    have a := h.x
    rw [ahead,if_pos (by omega)] at a
    exact (plus (b:=64) a (by have := h.left; unfold Dual.low depth at *; omega)).trans
      (by unfold Dual.low; omega)
  rw [status,clear,h.passed,y.eval law h.tables (by omega),and_assoc,adjacent]

theorem turn (law : LaneLaw) (h : Flow d s i z) (under : i < depth d.n)
    (clean : Clear (s.cpu.v 0)) :
    ∃ t, Path z e z.pc s (record z d.ptr d.n i) (if i+1 < depth d.n then z.pc else (z.pc+75)) t ∧
      Flow d t (i+1) z ∧ t.cpu.carry = some false := by
  let u := step Text.constants s (.test 0)
  have a : Path z e z.pc s (code [.test 0]) (z.pc+1) u :=
    Cursor.Track.one (c:=cursor e Text.constants) (i:=.test 0) (s:=s) (pc:=z.pc)
      (observe:=Vex.observe) (by cases z <;> decide +kernel) (by simp [cursor]) trivial
  have c : Path z e z.pc s (code (check z)) (z.pc+4) u := by
    refine a.link (branchAt (pc:=(z.pc+1)) (cc:=.equal) (dst:=(z.pc+4)) (wide:=false)
      (by cases z <;> decide +kernel) rfl ?_)
    change (if decide (Clear (s.cpu.v 0)) then (z.pc+4) else (z.pc+2)) = (z.pc+4)
    simp [clean]
  have fixed : Flow d u i z := ⟨⟨h.same,h.zero,h.stop,
    ⟨h.tables.hi,h.tables.lo,h.tables.cur,h.tables.nib,h.tables.ones,h.tables.top,h.tables.limit⟩⟩,h.size,h.left,h.right,h.count,
    h.far,h.hint,h.checked⟩
  obtain ⟨m,fst,half⟩ := zeroed law fixed under clean
  obtain ⟨v,snd,state⟩ := nextHalf law h.size half under
  have run := fst.link snd
  obtain ⟨w,old,pass⟩ := Dual.back law h.size state under
  have wing := old.replant (get:=Event.op) (ops:=Dual.third) (other:=program z) (k:=(z.pc+40))
    (straight e Text.constants) (by intros; rfl) rfl (by cases z <;> decide +kernel)
  obtain ⟨t,last,post,flag⟩ := Dual.close (image:=program z) (pc:=(z.pc+57))
    (by cases z <;> decide +kernel) (by cases z <;> decide +kernel) law h.size pass under
  rw [record,List.append_assoc _ _ (code [loop z])]
  exact ⟨t,((c.link run).link wing).link last,post,flag⟩

end Accelerando.Utf8.Brake
