import Accelerando.ISA.X86.Shuttle

namespace Accelerando.X86.Vex
open SysV

variable {x y : Word} {a b : Nat}

theorem exactWord (h : a < 2^64) : (BitVec.ofNat 64 a).toNat = a :=
  Nat.mod_eq_of_lt h

theorem plus (eq : x.toNat = a) (fits : a+b < 2^64) :
    (x + BitVec.ofNat 64 b).toNat = a+b := by
  rw [BitVec.toNat_add,eq,exactWord (by omega),Nat.mod_eq_of_lt fits]

theorem minus (eq : x.toNat = a) (le : b ≤ a) :
    (x - BitVec.ofNat 64 b).toNat = a-b := by
  have := x.isLt
  have small := exactWord (a := b) (by omega)
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,small,eq]; exact le),eq,small]

theorem noBorrow (eq : x.toNat = a) (small : b < 2^64) :
    (!decide (x.toNat < (BitVec.ofNat 64 b).toNat) &&
      !((x - BitVec.ofNat 64 b) == 0)) = true ↔ b < a := by
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,beq_eq_false_iff_ne]
  rw [exactWord small,eq]
  by_cases le : b ≤ a
  · rw [Ne,BitVec.toNat_eq,minus eq le,show (0 : Word).toNat = 0 from rfl]
    omega
  omega

theorem meets {s : Block.CPU} (i : Nat) (eq : gpr s i = a) (b : Nat) :
    Cond.above.holds (test s (gpr s i) b) = true ↔ b < a := by
  simp [Cond.holds,test,eq]
  omega

end Accelerando.X86.Vex
