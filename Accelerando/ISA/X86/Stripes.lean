import Accelerando.ISA.X86.Preserve
import Accelerando.Specs.Seven

namespace Accelerando.X86
open ISA Scan

theorem Block.signs_zero (x : Memory) :
    ((signs x).setWidth 64).toNat = 0 ↔ Scan.NoSign 32 x := by
  rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by have := (signs x).isLt; omega),
    show 0 = (0 : BitVec 32).toNat by rfl,← BitVec.toNat_eq]
  have bit (i : Nat) (h : i < 32) : (signs x).getLsbD i = (x i).msb := by
    rw [signs,Lanes.packed h,BitVec.msb_eq_getLsbD_last]
  constructor
  · intro zero i hi
    rw [Scan.byte,← bit i hi,zero]
    simp
  intro clean
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [bit i hi,(Scan.byte _).mp (clean i hi)]
  simp

namespace Packed

def strand (k : Vex.Binary) (m : Memory) (a offset : Nat) : Nat → Memory
  | 0 => Block.read32 m (a+offset)
  | i+1 => k.apply (strand k m a offset i) (Block.read32 m (a+((i+1)*64+offset)))

abbrev stripe := strand .bor

def folded (m : Memory) (a n : Nat) := union (stripe m a 0 n) (stripe m a 32 n)

theorem both (m : Memory) (a n : Nat) :
    Scan.NoSign 32 (folded m a n) ↔ Seven m a ((n+1)*64) := by
  have one (i : Nat) : Scan.NoSign 32 (Block.read32 m i) ↔ Seven m i 32 := by
    refine ⟨fun h j hj => ?_,fun h j hj => ?_⟩ <;>
      simpa only [Block.read32,Block.readBytes,if_pos hj] using h j hj
  have glue (x y : Memory) :
      Scan.NoSign 32 (union x y) ↔ Scan.NoSign 32 x ∧ Scan.NoSign 32 y := merge x y
  unfold folded stripe
  induction n with
  | zero =>
    rw [glue,strand,strand,one,one]
    exact (chop (n:=32) (k:=32)).symm
  | succ n ih =>
    rw [glue] at ih
    rw [glue,strand,strand,Vex.Binary.apply,Vex.Binary.apply,glue,glue,one,one,Nat.add_zero,
      ← Nat.add_assoc a ((n+1)*64) 32,Nat.succ_mul (n+1) 64,chop]
    rw [show Seven m (a+(n+1)*64) 64 ↔ _ from chop (n:=32) (k:=32)]
    exact ⟨fun h => ⟨ih.mp ⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,
      fun h => ⟨⟨(ih.mpr h.1).1,h.2.1⟩,(ih.mpr h.1).2,h.2.2⟩⟩

end Packed
end Accelerando.X86
