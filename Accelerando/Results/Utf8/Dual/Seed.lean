import Accelerando.Results.Utf8.Dual.Layout

namespace Accelerando.Utf8.Dual
open ISA X86 X86.SysV X86.Vex X86.Packed

set_option maxRecDepth 16384
variable {e : Slice.Entry} {s : Vex.State} {d : Buffer e}

structure Seeded (d : Buffer e) (s : Vex.State) : Prop where
  big : 32768 ≤ d.n
  ready : d.Ready s (64*depth d.n)
  stop : gpr s.cpu 8 = d.ptr+d.n-64
  other : gpr s.cpu 1 = d.ptr + seam d.n
  x : gpr s.cpu 9 = d.ptr+1856
  y : gpr s.cpu 2 = d.ptr+seam d.n+1792

private def span (w : Word) :=
  BitVec.ofNat 64 ((BitVec.ofNat 64 ((w-3521).toNat / 2^7)).toNat * 2^6)

private theorem width {n : Nat} {w : Word} (h : w.toNat = n) (big : 32768 ≤ n) :
    (span w).toNat = 64*depth n := by
  have := w.isLt
  change (BitVec.ofNat 64 ((BitVec.ofNat 64
    ((w-BitVec.ofNat 64 3521).toNat/128)).toNat * 64)).toNat = _
  rw [minus h (by omega),exactWord (a:=(n-3521)/128) (by omega),exactWord (by omega)]
  unfold depth; omega

private def origin (s : Vex.State) :=
  BitVec.ofNat 64 (gpr s.cpu 7+gpr s.cpu 6-3584)

private theorem splitAddr (ptr : gpr s.cpu 7 = d.ptr) (len : gpr s.cpu 6 = d.n)
    (big : 32768 ≤ d.n) :
    (origin s-span (s.cpu.g 6)).toNat = d.ptr + seam d.n := by
  have := d.fits
  have x : (origin s).toNat = d.ptr+d.n-3584 := by
    rw [origin,ptr,len,exactWord (by omega)]
  have y := width len big
  unfold depth at y
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,x,y]; omega),x,y,seam,depth]
  omega

theorem prime (big : 32768 ≤ d.n)
    (ptr : gpr s.cpu 7 = d.ptr) (len : gpr s.cpu 6 = d.n) (mem : s.mem = d.mem) :
    ∃ t, Path e 228 s (code seed) 238 t ∧ Seeded d t := by
  have fits := d.fits
  have addr := splitAddr ptr len big
  have mid : d.ptr + seam d.n + 1792 < d.ptr + d.n := by unfold seam depth; omega
  have safe : Safe e s seed := by
    refine ⟨trivial,trivial,?_,?_,trivial,trivial,trivial,trivial,?_,?_,trivial⟩
    · change 64 ≤ gpr s.cpu 7+gpr s.cpu 6 ∧ gpr s.cpu 7+gpr s.cpu 6-64 < 2^64
      rw [ptr,len]; omega
    · change 3584 ≤ gpr s.cpu 7+gpr s.cpu 6 ∧ gpr s.cpu 7+gpr s.cpu 6-3584 < 2^64
      rw [ptr,len]; omega
    · refine ⟨Nat.zero_le _,?_⟩
      change gpr s.cpu 7 + 1856 < 2^64
      omega
    refine ⟨Nat.zero_le _,?_⟩
    change (origin s-span (s.cpu.g 6)).toNat + 1792 < 2^64
    omega
  have path := walk (pc:=228) (by decide +kernel) safe
  refine ⟨act s seed,path,big,⟨mem,ptr,width len big,rfl,?_⟩,?_,addr,?_,?_⟩
  · funext i; exact BitVec.xor_self
  · change (BitVec.ofNat 64 (gpr s.cpu 7+gpr s.cpu 6-64)).toNat = _
    rw [ptr,len,exactWord (by omega)]
  · change (BitVec.ofNat 64 (gpr s.cpu 7+1856)).toNat = _
    rw [ptr,exactWord (by omega)]
  change (BitVec.ofNat 64 ((origin s-span (s.cpu.g 6)).toNat+1792)).toNat = _
  rw [addr,exactWord (by omega)]

private theorem opening (ok : Seeded d s) (i m : Nat) (bound : i+m ≤ 29) :
    Safe e s (warm i m) ∧ act s (warm i m) = s ∧
      trace s (warm i m) = exposed d.ptr (seam d.n) i m := by
  induction m generalizing i with
  | zero => exact ⟨trivial,rfl,rfl⟩
  | succ m ih =>
    have big := ok.big
    have a := ok.ready.origin
    have b := ok.other
    have high : 64 ≤ seam d.n ∧ seam d.n+1856 < d.n := by unfold seam depth; omega
    let x : Addr := {base := 7,disp := 64*(i : Int)}
    let y : Addr := {base := 1,disp := 64*(i : Int)-64}
    have lx : (-x.disp).toNat ≤ x.top s.cpu := by simp [x,Addr.top]; omega
    have ly : (-y.disp).toNat ≤ y.top s.cpu := by simp [y,Addr.top,b]; omega
    have px : x.value s.cpu = d.ptr+64*i := by simp [x,Addr.value,Addr.top,a]; omega
    have py : y.value s.cpu = d.ptr+seam d.n+64*i-64 := by
      simp [y,Addr.value,Addr.top,b]; omega
    obtain ⟨rest,same,log⟩ := ih (i+1) (by omega)
    refine ⟨⟨d.read lx px (by omega) (n:=1) (by omega),
      d.read ly py (by omega) (n:=1) (by omega),rest⟩,same,?_⟩
    change ⟨Op.hint x,.fetch (x.value s.cpu)⟩ :: ⟨Op.hint y,.fetch (y.value s.cpu)⟩ ::
      trace s (warm (i+1) m) = _
    rw [px,py,log]; rfl

theorem preload (ok : Seeded d s) :
    Path e 238 s (exposed d.ptr (seam d.n) 0 29) 296 s := by
  obtain ⟨safe,same,log⟩ := opening ok 0 29 (by decide)
  have path := walk (pc:=238) (by decide +kernel) safe
  rw [same,log] at path
  exact path

end Accelerando.Utf8.Dual
