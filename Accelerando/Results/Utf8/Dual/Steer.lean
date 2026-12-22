import Accelerando.Results.Utf8.Dual.Layout

namespace Accelerando.Utf8.Dual
open X86 X86.SysV X86.Vex X86.Packed ISA Stencil

set_option maxRecDepth 8192
variable {e : Slice.Entry} {s : Vex.State} {d : Buffer e} {i : Nat}

private theorem signals (s : Vex.State) :
    (act s first).cpu.v 0 = union (s.cpu.v 0) (signalAt s 0) := by rfl

private theorem actions (s : Vex.State) : trace s first = group (gpr s.cpu 7) 0 first := by rfl

theorem hints {z : Pitch} (h : Flow d s i z) (more : i < depth d.n) :
    let edge := decide (gpr s.cpu 6 < 64+64*z.lead)
    (if edge then s.cpu.g 2 else s.cpu.g 9).toNat = d.ptr + ahead d.n i z ∧
    (if edge then BitVec.ofNat 64 (gpr s.cpu 2+64) else s.cpu.g 2).toNat = d.ptr + next d.n i z := by
  dsimp only
  let endPair := decide (gpr s.cpu 6 < 64+64*z.lead)
  have eq : endPair = decide (¬i+z.lead < depth d.n) := by
    unfold endPair
    rw [h.count,decide_eq_decide]; omega
  have x : (if endPair then s.cpu.g 2 else s.cpu.g 9).toNat =
      if endPair then gpr s.cpu 2 else gpr s.cpu 9 := by
    split <;> rfl
  have y : (if endPair then BitVec.ofNat 64 (gpr s.cpu 2+64) else s.cpu.g 2).toNat =
      if endPair then (BitVec.ofNat 64 (gpr s.cpu 2+64)).toNat else gpr s.cpu 2 := by
    split <;> rfl
  have := h.hint
  have := d.fits
  have := range h.size more z
  rw [x,y,eq,h.hint,exactWord (by omega)]
  by_cases live : i+z.lead < depth d.n
  · simp [live,ahead,next,h.far live]
  simp [live,ahead,next,Nat.add_assoc]

/-- Dispatch two hints per turn. The first register becomes
    irrelevant as soon as the tail takes its place. -/
structure Steered (d : Buffer e) (s : Vex.State) (i : Nat) : Prop extends d.Fixed s where
  left : gpr s.cpu 7 = d.ptr + low i
  right : gpr s.cpu 1 = d.ptr + high d.n i
  count : gpr s.cpu 6 = 64*(depth d.n-i)
  x : gpr s.cpu 9 = d.ptr+ahead d.n i
  y : gpr s.cpu 2 = d.ptr+next d.n i
  passed : Clear (s.cpu.v 0) ↔ surveyed d.bytes d.n i ∧ Band (good d.bytes) (low i) 32

theorem steer (law : LaneLaw) (h : Flow d s i) (more : i < depth d.n) :
    ∃ t, Path e 339 s (group (d.ptr+low i) 0 first) 358 t ∧ Steered d t i := by
  have bounds := range h.size more
  have frame := d.fits
  have x := d.loadAt s h.same h.left (low i) 0 (by omega) bounds.1 (by omega)
  have safe : Safe e s first := by
    apply x.safeWindow.append
    refine ⟨trivial,x.safe 1 (by decide),trivial,trivial,?_,trivial,trivial,trivial,trivial,
      rfl,trivial,trivial,trivial,trivial,rfl,trivial⟩
    refine ⟨Nat.zero_le _,?_⟩
    change gpr s.cpu 2+64 < 2^64
    rw [h.hint]; omega
  have scan := walk (pc:=339) (by decide +kernel) safe
  rw [actions,h.left] at scan
  have keep : Frozen [1,6,7] [] first := by decide +kernel
  obtain ⟨a,b⟩ := hints h more
  refine ⟨_,scan,h.toFixed.through (by decide +kernel),
    (keep.g (by decide : 7 ∈ [1,6,7])).trans h.left,
    (keep.g (by decide : 1 ∈ [1,6,7])).trans h.right,
    (keep.g (by decide : 6 ∈ [1,6,7])).trans h.count,a,b,?_⟩
  rw [signals,clear,h.checked,x.eval law h.tables bounds.1]

end Accelerando.Utf8.Dual
