import Accelerando.Results.Utf8.Mosaic.Text

namespace Accelerando.Utf8.Mosaic
open X86 X86.SysV X86.Vex X86.Packed Stencil Scan

set_option maxRecDepth 8192

variable {e : Slice.Entry} {d : Buffer e} {s : Vex.State} {i k u : Nat}

/-- Cursor and checked frontier are distinct while a block is in flight. -/
structure Mark (d : Buffer e) (s : Vex.State) (p k : Nat) : Prop extends d.Fixed s where
  ptr : gpr s.cpu 7 = d.ptr+p
  bound : gpr s.cpu 6 = d.ptr+d.n-704
  tests : Clear (s.cpu.v 0) ↔ Seen d.bytes k

def Carry (d : Buffer e) (s : Vex.State) (k : Nat) :=
  NoSign 32 (s.cpu.v 1) ↔ Seven d.bytes (k-32) 32

private theorem sign (x : Stream) :
    NoSign 32 (union (mask (fill 240) x) (mask (fill 240) x)) ↔ NoSign 32 x := by
  have bit (i : Nat) : ((240 : Byte) &&& x i).toNat < 128 ↔ (x i).toNat < 128 := by
    rw [Scan.byte,Scan.byte,BitVec.msb_and]
    exact iff_of_eq (by rw [show (240 : Byte).msb = true by decide,Bool.true_and])
  simp only [NoSign,union,mask,fill,BitVec.or_self,bit]

private theorem readFlag (v : Stream) (j : Nat) :
    NoSign 32 (Utf8.load v j) ↔ Seven v j 32 := by
  refine ⟨fun h l hl => ?_, fun h l hl => ?_⟩ <;>
    simpa only [Utf8.load,Block.read32,Block.readBytes,if_pos hl] using h l hl

private theorem keep (δ : Int) (save : Bool) :
    Frozen [0,8] Buffer.constantRegs (slab δ save) ∧ Frozen [6,7] [] (slab δ save) := by
  cases save <;> exact of_decide_eq_true rfl

private theorem one (law : LaneLaw) (h : Mark d s k u) (δ : Int) (save : Bool)
    (atWord : (d.ptr+k : Nat) + δ = (↑(d.ptr+u) : Int))
    (lo : 3 ≤ u) (hi : u+32 ≤ d.n) :
    let op := slab δ save
    Safe e s op ∧ trace s op = group (d.ptr+k) 0 op ∧
    Mark d (act s op) k (u+32) ∧ (save → Carry d (act s op) (u+32)) := by
  have word := d.loadAt s h.same h.ptr u δ atWord lo hi
  have safe : Safe e s (slab δ save) := by
    apply ((word.safeWindow.append (show Safe e (act s (Text.window δ))
      [Text.lastNibble δ] from ⟨word.safe 1 (by decide),trivial⟩)).append ?_).append
    · repeat' constructor
    cases save <;> repeat' constructor
  have log : trace s (slab δ save) = group (gpr s.cpu 7) 0 (slab δ save) := by
    cases save <;> rfl
  have eq : (act s (slab δ save)).cpu.v 0 = union (s.cpu.v 0) (signalAt s δ) := by
    simp only [signalAt,Int.ofNat_zero,Int.sub_zero]
    cases save <;> rfl
  obtain ⟨steady,regs⟩ := keep δ save
  refine ⟨safe,by rw [log,h.ptr],⟨h.toFixed.through steady,
    (regs.g (by decide : 7 ∈ [6,7])).trans h.ptr,
    (regs.g (by decide : 6 ∈ [6,7])).trans h.bound,?_⟩,?_⟩
  · rw [eq,clear,h.tests,word.eval law h.tables lo]
    simpa only [Nat.zero_add,Seen] using adjacent (p:=good d.bytes) (a:=0) (n:=u) (w:=32)
  intro yes
  subst save
  let a := Block.read32 s.mem (Addr.value {base := 7,disp := δ} s.cpu)
  change NoSign 32 (union (mask (s.cpu.v 14) a) (mask (s.cpu.v 14) a)) ↔ _
  have read : a = Utf8.load d.bytes u := by
    simpa only [Int.ofNat_zero,Int.sub_zero,Nat.sub_zero] using word.value 0 (by decide)
  rw [h.tables.top,read,sign,readFlag,Nat.add_sub_cancel]

private theorem last {t : Vex.State}
    (flag : decide (u = 0) → Carry d t (k+32*i))
    (tail : 0 < u → Carry d (act t (slabs i u)) (k+32*(i+u))) :
    Carry d (act t (slabs i u)) (k+32*(i+u)) := by
  cases u with
  | zero => exact flag rfl
  | succ => exact tail (by omega)

theorem sweep (law : LaneLaw) (h : Mark d s k (k+32*i)) (lo : 3 ≤ k)
    (hi : k+32*(i+u) ≤ d.n) :
    let ops := slabs i u
    Safe e s ops ∧ trace s ops = group (d.ptr+k) 0 ops ∧
    Mark d (act s ops) k (k+32*(i+u)) ∧ (0 < u → Carry d (act s ops) (k+32*(i+u))) := by
  induction u generalizing i s with
  | zero => exact ⟨trivial,rfl,h,by omega⟩
  | succ u ih =>
    let op := slab (32*(i : Int)) (decide (u = 0))
    obtain ⟨safe,log,next,flag⟩ := one law h (32*(i : Int)) (decide (u = 0))
      (by omega) (by omega) (by omega)
    rw [show k+32*i+32 = k+32*(i+1) by omega] at next flag
    obtain ⟨more,tail,done,carry⟩ := ih (i:=i+1) next (by omega)
    dsimp only [slabs]
    rw [show i+u.succ = i+1+u by omega]
    have exec : act s (op ++ slabs (i+1) u) = act (act s op) (slabs (i+1) u) :=
      List.foldl_append
    rw [exec]
    refine ⟨safe.append more,?_,done,fun _ => ?_⟩
    · unfold trace
      rw [ISA.Cursor.log_append]
      change trace s op ++ trace (act s op) (slabs (i+1) u) = _
      rw [show trace s op = _ from log,tail]
      exact List.map_append.symm
    exact last (i:=i+1) (k:=k) (t:=act s op) (u:=u) flag carry

end Accelerando.Utf8.Mosaic
