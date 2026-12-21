import Accelerando.ISA.X86.Vector

namespace Accelerando.X86.Packed
open ISA.Lanes

def permute (x y : Vector) (imm : Nat) : Vector := fun i =>
  let control := if i < 16 then imm else imm / 16
  let which := if control % 4 < 2 then x else y
  if control % 16 < 8 then which (control%2*16 + i%16) else 0

def align (x y : Vector) (n : Nat) : Vector := fun i =>
  let j := i%16+n
  let base := i/16*16
  if j < 16 then y (base+j) else if j < 32 then x (base+(j-16)) else 0

def right (x : Vector) (n : Nat) : Vector := fun j =>
  let i := j/2*2
  let word := (x i).toNat + 256*(x (i+1)).toNat
  BitVec.ofNat 8 (word / 2^n / 256^(j%2))

def average (x y : Vector) : Vector :=
  fun i => BitVec.ofNat 8 (((x i).toNat + (y i).toNat + 1) / 2)

def mask (x y : Vector) : Vector := fun i => x i &&& y i
def union (x y : Vector) : Vector := fun i => x i ||| y i
def toggle (x y : Vector) : Vector := fun i => x i ^^^ y i
def fill (b : Byte) : Vector := fun _ => b

def Clear (x : Vector) := ∀ i < 32, x i = 0
def table (f : Byte → Byte) : Vector := fun i => f (BitVec.ofNat 8 (i % 16))

variable {i d : Nat} {x y : Vector}

instance (x : Vector) : Decidable (Clear x) :=
  decidable_of_iff (∀ i : Fin 32, x i.val = 0)
    ⟨fun all i lt => all ⟨i,lt⟩,fun all i => all i.val i.isLt⟩

theorem mask_flip (x y : Vector) : mask x y = mask y x := by
  funext
  apply BitVec.and_comm

theorem clear : Clear (union x y) ↔ Clear x ∧ Clear y := by
  have zero (a b : Byte) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := BitVec.or_eq_zero_iff
  simp only [Clear,union,zero,forall_and]

theorem track (lt : i < 32) (short : d ≤ 16) :
    align x (permute x x 8) (16-d) i = if d ≤ i then x (i-d) else 0 := by
  unfold align
  dsimp only
  split
  · by_cases h : i < 16
    · simp only [permute,if_pos (by omega : i / 16 * 16 + (i % 16 + (16 - d)) < 16)]
      rw [if_neg (by omega : ¬ d ≤ i)]
      rfl
    simp only [permute,if_neg (by omega : ¬ i / 16 * 16 + (i % 16 + (16 - d)) < 16)]
    rw [if_pos (by omega : d ≤ i)]
    change x (0 + _ % 16) = _
    congr 1; omega
  rw [if_pos (by omega),if_pos (by omega)]
  congr 1; omega

theorem lower (x : Byte) : (x &&& 15).toNat = x.toNat % 16 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 4

private theorem top (x : Byte) : (240 &&& x).toNat = x.toNat / 16 * 16 := by
  exact (by decide +kernel : ∀ b : Byte, (240 &&& b).toNat = b.toNat / 16 * 16) x

/-- Masking before the shift prevents spill between adjacent bytes. -/
theorem upper (x : Vector) (j : Nat) : right (mask (fill 240) x) 4 j = x j >>> 4 := by
  apply BitVec.toNat_inj.mp
  simp only [mask,fill,top,right,BitVec.toNat_ofNat,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  have := (x j).isLt
  by_cases h : j%2 = 0
  · rw [h,show j/2*2 = j by omega]
    omega
  rw [show j%2 = 1 by omega,show j/2*2+1 = j by omega]
  have := (x (j/2*2)).isLt
  omega

theorem threshold (x : Vector) (i : Nat) (k : Byte) (small : 0 < k.toNat ∧ k.toNat < 128) :
    average (fill (k+k-1)) x i = (x i >>> 1) + k := by
  apply BitVec.toNat_inj.mp
  have twice : (k+k).toNat = k.toNat+k.toNat := by
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
  have le : (1 : Byte) ≤ k+k := BitVec.le_def.mpr (by change 1 ≤ _; omega)
  simp only [average,fill,BitVec.toNat_ofNat,BitVec.toNat_sub_of_le le,twice,
    show (1 : Byte).toNat = 1 from rfl,BitVec.toNat_add,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  omega

theorem lookup (f : Byte → Byte) (control : Vector) (small : (control i).toNat < 16) :
    Block.shuffle (table f) control i = f (control i) := by
  unfold Block.shuffle table
  dsimp only
  rw [if_pos (by omega)]
  congr 1
  apply BitVec.toNat_inj.mp
  rw [BitVec.toNat_ofNat]
  omega

theorem unsigned (x y : Vector) (i : Nat) :
    saturate x y i = if x i < y i then 0 else x i - y i := by
  apply BitVec.toNat_inj.mp
  simp only [saturate,BitVec.toNat_ofNat]
  split
  · next lt =>
    rw [BitVec.lt_def] at lt
    rw [Nat.sub_eq_zero_of_le (by omega)]
    rfl
  · next ge =>
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_not_lt
      (mt BitVec.lt_def.mpr ge)))]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) (x i).isLt)

end Accelerando.X86.Packed
