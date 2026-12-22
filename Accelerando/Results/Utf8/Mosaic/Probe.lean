import Accelerando.Results.Utf8.Mosaic.Paint

namespace Accelerando.Utf8.Mosaic
open X86 X86.SysV X86.Vex X86.Packed Stencil Scan

set_option maxRecDepth 8192

variable {e : Slice.Entry} {d : Buffer e} {s : Vex.State} {p k n : Nat} {v : Stream}

theorem skip (past : 32 ≤ k) (seed : Seven v (k-32) 32) (clean : Seven v k n) :
    Seen v k ↔ Seen v (k+n) := by
  have all : Seven v (k-32) (32+n) := chop.mpr ⟨seed,by rw [Nat.sub_add_cancel past]; exact clean⟩
  have band : Band (good v) k n := by
    intro i hi
    have plain (j : Nat) (le : j ≤ 2) : (lane start v (k+i) j).toNat < 128 := by
      rw [lane,if_pos (by omega)]
      have h := all (i+31-j) (by omega)
      rw [show k-32+(i+31-j) = k+i-1-j by omega] at h
      exact h
    have := plain 0 (by decide)
    have := plain 1 (by decide)
    have := plain 2 (by decide)
    have := clean i hi
    unfold good Test
    rw [if_neg (by omega),if_pos (by omega)]
    unfold Tail; omega
  simpa only [Seen,Nat.zero_add,and_iff_left band] using
    (adjacent (p:=good v) (a:=0) (n:=k) (w:=n))

def clean (v : Stream) (k : Nat) (second : Bool) :=
  (if second then True else Seven v (k-32) 32) ∧ Seven v (k+if second then 128 else 0) 128

theorem plain (b : Bool) (h : Mark d s k p) (seed : b = false → Carry d s k) :
    NoSign 32 ((act s (probe b)).cpu.v 1) ↔ clean d.bytes k b := by
  have physical (i : Nat) :
      NoSign 32 (folded s.mem (gpr s.cpu 7+i) 1) ↔ Seven d.bytes (k+i) 128 := by
    rw [Packed.both,h.ptr,h.same]
    simp only [Seven,Buffer.bytes,Nat.add_assoc]
  cases b
  · let m := s.mem
    let a := gpr s.cpu 7
    let x := Block.read32 m (a+0)
    let y := Block.read32 m (a+32)
    let z := Block.read32 m (a+64)
    let w := Block.read32 m (a+96)
    have four : NoSign 32 (union (union x z) (union y w)) ↔ Seven d.bytes (k+0) 128 :=
      physical 0
    change NoSign 32 (union (union (union (s.cpu.v 1) x) z) (union y w)) ↔
      Seven d.bytes (k-32) 32 ∧ Seven d.bytes (k+0) 128
    have prev := seed rfl
    unfold Carry at prev
    rw [← prev,← four]
    have glue (x y : Stream) :
        NoSign 32 (union x y) ↔ NoSign 32 x ∧ NoSign 32 y := merge x y
    simp only [glue,and_assoc]
  change NoSign 32 (union
    (union (Block.read32 s.mem (gpr s.cpu 7+128)) (Block.read32 s.mem (gpr s.cpu 7+192)))
    (union (Block.read32 s.mem (gpr s.cpu 7+160)) (Block.read32 s.mem (gpr s.cpu 7+224)))) ↔
      True ∧ Seven d.bytes (k+128) 128
  rw [true_and,← physical]
  simp only [folded,stripe,strand,Binary.apply,Nat.add_assoc]

theorem test (b : Bool) (h : Mark d s k p) (seed : b = false → Carry d s k) (hi : k+256 ≤ d.n) :
    let t := act s (probe b)
    Safe e s (probe b) ∧ trace s (probe b) = group (d.ptr+k) 0 (probe b) ∧
    Mark d t k p ∧ t.cpu.carry.isSome ∧
    (Cond.above.holds t.cpu = false ↔ clean d.bytes k b) := by
  have room (i : Nat) (ok : i ≤ 224) : Read e s.cpu {base := 7,disp := i} 32 := by
    refine d.read (addr:=d.ptr+k+i) ?_ ?_ (by omega) (by omega)
    · simp
    simp [Addr.value,Addr.top,h.ptr]
  have safe : Safe e s (probe b) := by
    cases b
    · exact ⟨room 0 (by decide),room 32 (by decide),room 64 (by decide),room 96 (by decide),
        trivial,trivial,trivial,trivial⟩
    exact ⟨room 128 (by decide),room 160 (by decide),room 192 (by decide),room 224 (by decide),
      trivial,trivial,trivial,trivial⟩
  have log : trace s (probe b) = group (gpr s.cpu 7) 0 (probe b) := by cases b <;> rfl
  have keep : Frozen [0,8] Buffer.constantRegs (probe b) := by cases b <;> decide +kernel
  refine ⟨safe,by rw [log,h.ptr],⟨h.toFixed.through keep,?_,?_,?_⟩,?_,?_⟩
  · cases b <;> exact h.ptr
  · cases b <;> exact h.bound
  · cases b <;> exact h.tests
  · cases b <;> rfl
  have eq := plain b h seed
  let value := ((Block.signs ((act s (probe b)).cpu.v 1)).setWidth 64).toNat
  have cc : (!decide (value < 0) && !decide (value = 0)) = false ↔ clean d.bytes k b := by
    simp only [Nat.not_lt_zero,decide_false,Bool.not_false,Bool.true_and,
      Bool.not_eq_false',decide_eq_true_eq]
    exact (Block.signs_zero _).trans eq
  cases b <;> exact cc

end Accelerando.Utf8.Mosaic
