import Accelerando.Results.Utf8.Brake.Text
import Accelerando.Results.Utf8.Dual.Machine

namespace Accelerando.Utf8.Brake
open X86 X86.Vex X86.Packed X86.SysV ISA Stencil
open Dual (Flow Across ahead next depth)

set_option maxRecDepth 16384
set_option maxHeartbeats 550000
variable {s : Vex.State} {e : Slice.Entry} {d : Buffer e} {i : Nat}

private def steer (s : Vex.State) := step Text.constants s (.cmov .below 2 10)

private structure Half (d : Buffer e) (s : Vex.State) (i : Nat) : Prop extends d.Fixed s where
  left : gpr s.cpu 7 = d.ptr+Dual.low i
  right : gpr s.cpu 1 = d.ptr+Dual.high d.n i
  count : gpr s.cpu 6 = 64*(depth d.n-i)
  x : gpr s.cpu 9 = d.ptr+ahead d.n i
  y : gpr (steer s).cpu 2 = d.ptr+next d.n i
  flags : s.cpu.carry.isSome
  passed : Clear (s.cpu.v 0) ↔ Dual.surveyed d.bytes d.n i ∧ Band (good d.bytes) (Dual.low i) 32

private theorem zeroed (law : LaneLaw) (h : Flow d s i) (under : i < depth d.n)
    (clean : Clear (s.cpu.v 0)) :
    ∃ t, Path e 343 s (group (d.ptr+Dual.low i) 0 fresh) 360 t ∧ Half d t i := by
  have limits := Dual.range h.size under
  have frame := d.fits
  obtain ⟨a,b⟩ := Dual.hints h under
  have x := d.loadAt s h.same h.left (Dual.low i) 0 (by omega) limits.1 (by omega)
  have safe : Safe e s fresh := by
    refine ⟨x.safe 0 (by decide),x.safe 1 (by decide),x.safe 2 (by decide),x.safe 3 (by decide),
      trivial,x.safe 1 (by decide),trivial,trivial,?_,trivial,trivial,trivial,trivial,rfl,
      trivial,trivial,trivial,trivial⟩
    refine ⟨Nat.zero_le _,?_⟩
    change gpr s.cpu 2+64 < 2^64
    rw [h.hint]; omega
  have location : Cursor.Linear linear program 343 fresh := by decide +kernel
  have run : Path e 343 s (trace s fresh) 360 (act s fresh) :=
    (location.run (straight e Text.constants) safe).track
  rw [show trace s fresh = group (gpr s.cpu 7) 0 fresh from rfl,h.left] at run
  have keep : Frozen [1,6,7] [] fresh := by decide +kernel
  refine ⟨_,run,h.toFixed.through (by decide +kernel),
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

private theorem nextHalf (law : LaneLaw) (big : 32768 ≤ d.n) (h : Half d s i)
    (under : i < depth d.n) :
    ∃ t, Path e 360 s (group (d.ptr+Dual.low i) (ahead d.n i-Dual.low i) follow) 379 t ∧
      Across d t i := by
  have limits := Dual.range big under
  have frame := d.fits
  have y := d.loadAt s h.same h.left (Dual.low i+32) 32 (by omega) (by omega) (by omega)
  have first := y.safe 0 (by decide)
  rw [Int.ofNat_zero,Int.sub_zero] at first
  have safe : Safe e s follow := by
    refine ⟨first,h.flags,y.safe 1 (by decide),y.safe 2 (by decide),
      y.safe 3 (by decide),y.safe 1 (by decide),?_,trivial,trivial,trivial,trivial,
      trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
    apply d.read (Nat.zero_le _) _ (addr:=d.ptr+ahead d.n i) (by omega) (by omega)
    exact h.x
  have location : Cursor.Linear linear program 360 follow := by decide +kernel
  have run : Path e 360 s (trace s follow) 379 (act s follow) :=
    (location.run (straight e Text.constants) safe).track
  rw [log s (ahead d.n i-Dual.low i) (by rw [h.x,h.left]; omega),h.left] at run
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

theorem turn (law : LaneLaw) (h : Flow d s i) (under : i < depth d.n)
    (clean : Clear (s.cpu.v 0)) :
    ∃ t, Path e 339 s (record d.ptr d.n i) (if i+1 < depth d.n then 339 else 414) t ∧
      Flow d t (i+1) ∧ t.cpu.carry = some false := by
  let u := step Text.constants s (.test 0)
  have a : Path e 339 s (code [.test 0]) 340 u :=
    Cursor.Track.one (c:=cursor e Text.constants) (i:=.test 0) (s:=s) (pc:=339)
      (observe:=Vex.observe) (by decide +kernel) (by simp [cursor]) trivial
  have c : Path e 339 s (code check) 343 u := by
    refine a.link (branchAt (pc:=340) (cc:=.equal) (dst:=343) (wide:=false)
      (by decide +kernel) rfl ?_)
    change (if decide (Clear (s.cpu.v 0)) then 343 else 341) = 343
    simp [clean]
  have fixed : Flow d u i := ⟨⟨h.same,h.zero,h.stop,
    ⟨h.tables.hi,h.tables.lo,h.tables.cur,h.tables.nib,h.tables.ones,h.tables.top,h.tables.limit⟩⟩,h.size,h.left,h.right,h.count,
    h.far,h.hint,h.checked⟩
  obtain ⟨m,fst,half⟩ := zeroed law fixed under clean
  obtain ⟨v,snd,state⟩ := nextHalf law h.size half under
  have run := fst.link snd
  obtain ⟨w,old,pass⟩ := Dual.back law h.size state under
  have wing := old.replant (get:=Event.op) (ops:=Dual.third) (other:=program) (k:=379)
    (straight e Text.constants) (by intros; rfl) rfl (by decide +kernel)
  obtain ⟨t,last,post,flag⟩ := Dual.close (image:=program) (pc:=396)
    (by decide +kernel) (by decide +kernel) law h.size pass under
  rw [record,List.append_assoc _ _ (code [Dual.loop])]
  exact ⟨t,((c.link run).link wing).link last,post,flag⟩

end Accelerando.Utf8.Brake
