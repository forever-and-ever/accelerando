import Accelerando.Results.Utf8.Initial

namespace Accelerando.Utf8.Buffer
open X86 X86.SysV X86.Vex X86.Packed ISA Stencil

variable {e : Slice.Entry} {d : Buffer e} {s : Vex.State} {k : Nat}

/-- The first half advances RDI; the second reads backwards from it.
    Only after those reads may the pointer be clamped for the next trip. -/
private def reach (s : Vex.State) :=
  let r := s.cpu
  (if Cond.below.holds (test r (gpr r 6) 4160) then r.g 0 else r.g 2).toNat

private theorem Scanning.range (h : d.Scanning s k) :
    64 ≤ d.atCut k ∧ d.atCut k ≤ k ∧ k ≤ d.atCut k+64 ∧ d.atCut k+64 ≤ d.n := by
  have := d.long
  have := h.begun
  have := h.more
  unfold atCut; omega

private theorem Scanning.distance (h : d.Scanning s k) : reach s = lead (d.n-k) := by
  simp [reach,Cond.holds,test,h.remaining,lead]
  split
  · exact h.zero
  next no => exact h.aim (by omega)

private theorem Scanning.hint (h : d.Scanning s k) :
    gpr s.cpu 7 + reach s + 1 ≤ d.ptr + d.n := by
  rw [h.distance,h.ptr]
  have := h.range
  unfold lead
  split <;> omega

private theorem leftTrace (s : Vex.State) :
    trace s Text.left = group (gpr s.cpu 7) (reach s) Text.left := by rfl

private theorem rightTrace (s : Vex.State) :
    trace s Text.right = group (gpr s.cpu 7) 0 Text.right := by rfl

private theorem leftRegs (s : Vex.State) :
    let t := act s Text.left
    gpr t.cpu 7 = (s.cpu.g 7 + 64).toNat ∧
    gpr t.cpu 6 = gpr s.cpu 6 ∧ gpr t.cpu 2 = reach s := by
  simp [act,Text.left,Text.window,Text.lastNibble,Text.pack,Text.size,step,
    registers,Block.vector,test,Block.put,Block.arithmetic,gpr,reach,Cond.holds]
  rfl

private theorem rightRegs (s : Vex.State) :
    let t := act s Text.right
    gpr t.cpu 7 = min (gpr s.cpu 7) (gpr s.cpu 8) ∧
    gpr t.cpu 6 = (s.cpu.g 6 - 64).toNat ∧
    gpr t.cpu 2 = gpr s.cpu 2 ∧ t.cpu.carry.isSome ∧
    (Cond.above.holds t.cpu = true ↔ 64 < gpr s.cpu 6) := by
  refine ⟨?_,rfl,rfl,rfl,?_⟩
  · change (if Cond.above.holds (test s.cpu (gpr s.cpu 7) (gpr s.cpu 8))
        then s.cpu.g 8 else s.cpu.g 7).toNat = _
    have cc := meets (s:=s.cpu) 7 rfl (gpr s.cpu 8)
    split
    · next go => rw [Nat.min_eq_right (Nat.le_of_lt (cc.mp go))]; rfl
    · next no => rw [Nat.min_eq_left (Nat.le_of_not_lt (mt cc.mpr no))]; rfl
  exact noBorrow (x:=s.cpu.g 6) (b:=64) rfl (by decide)

private theorem safeLeft (h : d.Scanning s k) (x : d.Loaded s (d.atCut k) 0) :
    Safe e s Text.left := by
  have lo : d.ptr ≤ gpr s.cpu 7 + reach s := by rw [h.ptr]; omega
  have hi := h.hint
  have fit := d.fits
  apply x.safeWindow.append
  refine ⟨trivial,x.safe 1 (by decide),trivial,trivial,trivial,rfl,
    trivial,trivial,trivial,trivial,?_,trivial,trivial,trivial,trivial,trivial,trivial⟩
  refine ⟨⟨Nat.zero_le _,?_⟩,?_⟩
  · change gpr s.cpu 7 + reach s < 2^64
    omega
  change Input e (gpr s.cpu 7 + reach s) 1 ∨ Private e (gpr s.cpu 7 + reach s) 1
  rcases d.inside with input|stack
  · left; unfold Input at *; omega
  right; unfold Private at *; omega

private theorem safeRight {j : Nat} (x : d.Loaded s j (-32)) : Safe e s Text.right := by
  apply x.safeWindow.append
  exact ⟨trivial,x.safe 1 (by decide),trivial,trivial,trivial,rfl,
    trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩

structure Trip (d : Buffer e) (t : Vex.State) (k : Nat) : Prop extends d.Fixed t where
  live : t.cpu.carry.isSome
  taken : Cond.above.holds t.cpu = true ↔ k+64 < d.n
  passed : Clear (t.cpu.v 0) ↔ Seen d.bytes (d.atCut k+64)
  next : k+64 < d.n → d.Scanning t (k+64)

theorem step (law : LaneLaw) (h : d.Scanning s k) :
    ∃ t, Path e 70 s
      (group (d.ptr + d.atCut k) (lead (d.n-k)) Text.left ++
       group (d.ptr + d.atCut k + 64) 0 Text.right) 109 t ∧ d.Trip t k := by
  have span := h.range
  have fits := d.fits
  have read := d.loadAt s h.same h.ptr (d.atCut k) 0 (by omega) (by omega) (by omega)
  have left := line (pc:=70) (by decide) (safeLeft h read)
  rw [leftTrace,h.ptr,h.distance] at left
  let r := act s Text.left
  have stable : d.Fixed r := h.toFixed.through (by decide +kernel)
  obtain ⟨ptr,count,aim⟩ := leftRegs s
  have inc : gpr r.cpu 7 = d.ptr + d.atCut k + 64 :=
    ptr.trans (plus (b:=64) h.ptr (by omega))
  have dec : gpr r.cpu 6 = d.n-k := count.trans h.remaining
  have aimAt : gpr r.cpu 2 = lead (d.n-k) := aim.trans h.distance
  have high := d.loadAt r stable.same inc (d.atCut k+32) (-32) (by omega) (by omega) (by omega)
  have right := line (pc:=90) (by decide) (safeRight high)
  rw [rightTrace,inc] at right
  let t := act r Text.right
  have out : d.Fixed t := stable.through (by decide +kernel)
  obtain ⟨clamp,len,dist,live,taken⟩ := rightRegs r
  have ok : Clear (t.cpu.v 0) ↔ Seen d.bytes (d.atCut k+64) := by
    rw [show t = act r Text.right from rfl,rightEq,clear,high.eval law stable.tables (by omega)]
    rw [show r = act s Text.left from rfl,leftEq,clear,read.eval law h.tables (by omega),
      h.passed,and_assoc,adjacent]
    exact cover span.2.1 span.2.2.1
  have test : Cond.above.holds t.cpu = true ↔ k+64 < d.n := by
    rw [taken,dec]; omega
  refine ⟨t,left.link right,out,live,test,ok,?_⟩
  intro more
  have cut : d.atCut k = k := by unfold atCut; omega
  refine ⟨out,by omega,more,?_,?_,?_,?_⟩
  · rw [clamp,inc,cut,stable.stop]
    have := d.long
    unfold atCut; omega
  · exact len.trans ((minus (b:=64) dec (by omega)).trans (by omega))
  · intro room
    rw [dist,aimAt,lead,if_neg (by omega)]
  · rw [cut] at ok
    exact ok

end Accelerando.Utf8.Buffer
