import Accelerando.Results.Utf8.Dual.Steer

namespace Accelerando.Utf8.Dual
open X86 X86.SysV X86.Vex X86.Packed ISA Stencil

set_option maxRecDepth 8192
variable {e : Slice.Entry} {s : Vex.State} {d : Buffer e} {i : Nat}

private theorem facts (s : Vex.State) :
    let t := act s second
    gpr t.cpu 7 = (s.cpu.g 7 + 64).toNat ∧ gpr t.cpu 9 = (s.cpu.g 9 + 64).toNat ∧
    t.cpu.v 0 = union (s.cpu.v 0) (signalAt s 32) :=
  ⟨rfl,rfl,rfl⟩

private theorem fetch {r a : Nat} (addr : gpr s.cpu r = d.ptr + a) (live : a+1 ≤ d.n) :
    Read e s.cpu {base := r} 1 :=
  d.read (Nat.zero_le _) addr (by omega) (by omega)

private theorem send (s : Vex.State) (k : Nat) (atHint : gpr s.cpu 9 = gpr s.cpu 7+k) :
    trace s second = group (gpr s.cpu 7) k second := by
  simp only [trace,second,Text.window,Text.lastNibble,Text.pack,List.cons_append,
    List.nil_append,Cursor.log,observe,group,List.map_cons,List.map_nil,step,store,
    registers,Block.vector,Addr.value,Addr.top,Option.map_none,Option.getD_none,
    Nat.add_zero,gpr] at *
  rw [atHint]; rfl

structure Across (d : Buffer e) (s : Vex.State) (i : Nat) (z : Pitch := .h28) : Prop extends d.Fixed s where
  left : gpr s.cpu 7 = d.ptr + low (i+1)
  right : gpr s.cpu 1 = d.ptr + high d.n i
  count : gpr s.cpu 6 = 64*(depth d.n-i)
  far : i+1+z.lead < depth d.n → gpr s.cpu 9 = d.ptr + low (i+1+z.lead)
  y : gpr s.cpu 2 = d.ptr + next d.n i z
  passed : Clear (s.cpu.v 0) ↔ surveyed d.bytes d.n i ∧ Band (good d.bytes) (low i) 64

theorem cross (law : LaneLaw) (big : 32768 ≤ d.n) (h : Steered d s i) (more : i < depth d.n) :
    ∃ t, Path e 358 s (group (d.ptr+low i) (ahead d.n i-low i) second) 376 t ∧
      Across d t i := by
  have bounds := range big more
  have frame := d.fits
  have x := d.loadAt s h.same h.left (low i+32) 32 (by omega) (by omega) (by omega)
  have safe : Safe e s second := by
    apply x.safeWindow.append
    exact ⟨fetch h.x (by omega),x.safe 1 (by decide),trivial,trivial,trivial,
      trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  have scan := walk (pc:=358) (by decide +kernel) safe
  rw [send s (ahead d.n i-low i) (by rw [h.left,h.x]; omega),h.left] at scan
  obtain ⟨left,far,status⟩ := facts s
  have keep : Frozen [1,2,6] [] second := by decide +kernel
  refine ⟨_,scan,h.toFixed.through (by decide +kernel),?_,
    (keep.g (by decide : 1 ∈ [1,2,6])).trans h.right,
    (keep.g (by decide : 6 ∈ [1,2,6])).trans h.count,?_,
    (keep.g (by decide : 2 ∈ [1,2,6])).trans h.y,?_⟩
  · rw [left]
    exact (plus (b:=64) h.left (by omega)).trans (by unfold low; omega)
  · intro active
    rw [far]
    have a := h.x
    rw [ahead,if_pos (by omega)] at a
    unfold low at *
    exact (plus (b:=64) a (by have := h.x; unfold depth at *; omega)).trans (by omega)
  rw [status,clear,h.passed,x.eval law h.tables (by omega),and_assoc,adjacent]

private theorem middle (s : Vex.State) :
    let t := act s third
    gpr t.cpu 2 = (s.cpu.g 2 + 64).toNat ∧
    t.cpu.v 0 = union (s.cpu.v 0) (signalAt s 0 1) := ⟨rfl,rfl⟩

private theorem sendRight (s : Vex.State) (k : Nat) (atHint : gpr s.cpu 2 = gpr s.cpu 1+k) :
    trace s third = group (gpr s.cpu 1) k third := by
  simp only [trace,third,Text.window,Text.lastNibble,Text.pack,List.cons_append,
    List.nil_append,Cursor.log,observe,group,List.map_cons,List.map_nil,step,store,
    registers,Block.vector,Addr.value,Addr.top,Option.map_none,Option.getD_none,
    Nat.add_zero,gpr] at *
  rw [atHint]; rfl

structure Return (d : Buffer e) (s : Vex.State) (i : Nat) (z : Pitch := .h28) : Prop extends d.Fixed s where
  left : gpr s.cpu 7 = d.ptr + low (i+1)
  right : gpr s.cpu 1 = d.ptr + high d.n i
  count : gpr s.cpu 6 = 64*(depth d.n-i)
  far : i+1+z.lead < depth d.n → gpr s.cpu 9 = d.ptr + low (i+1+z.lead)
  hint : gpr s.cpu 2 = d.ptr + lead d.n (i+1) z
  passed : Clear (s.cpu.v 0) ↔ (surveyed d.bytes d.n i ∧ Band (good d.bytes) (low i) 64) ∧
    Band (good d.bytes) (high d.n i) 32

theorem back {z : Pitch} (law : LaneLaw) (big : 32768 ≤ d.n) (h : Across d s i z) (more : i < depth d.n) :
    ∃ t, Path e 376 s (group (d.ptr+high d.n i) (next d.n i z-high d.n i) third) 393 t ∧
      Return d t i z := by
  have bounds := range big more z
  have frame := d.fits
  have x := d.loadAt s h.same h.right (high d.n i) 0 (by omega) (by omega) (by omega)
  have safe : Safe e s third := by
    apply x.safeWindow.append
    exact ⟨fetch h.y (by omega),x.safe 1 (by decide),trivial,trivial,trivial,trivial,
      trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  have scan := walk (pc:=376) (by decide +kernel) safe
  rw [sendRight s (next d.n i z-high d.n i) (by rw [h.right,h.y]; omega),h.right] at scan
  have keep : Frozen [1,6,7,9] [] third := by decide +kernel
  obtain ⟨dist,status⟩ := middle s
  refine ⟨_,scan,h.toFixed.through (by decide +kernel),
    (keep.g (by decide : 7 ∈ [1,6,7,9])).trans h.left,
    (keep.g (by decide : 1 ∈ [1,6,7,9])).trans h.right,
    (keep.g (by decide : 6 ∈ [1,6,7,9])).trans h.count,
    fun hi => (keep.g (by decide : 9 ∈ [1,6,7,9])).trans (h.far hi),?_,?_⟩
  · rw [dist]
    exact (plus (b:=64) h.y (by omega)).trans (by rw [Nat.add_assoc,aim big z])
  rw [status,clear,h.passed,x.eval law h.tables (by omega)]

end Accelerando.Utf8.Dual
