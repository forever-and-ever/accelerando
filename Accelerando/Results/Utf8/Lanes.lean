import Accelerando.ISA.X86.Packed
import Accelerando.Results.Utf8.Boundary
import Accelerando.Results.Utf8.Circuit

namespace Accelerando.Utf8
open Stencil X86 X86.Packed
open ISA.Lanes (saturate)

def mix (x a b c : Stream) :=
  let xhi := right (mask (fill 240) x) 4
  let ahi := right (mask (fill 240) a) 4
  let alo := mask (fill 15) a
  let old := union (average (fill 31) b) (average (fill 15) c)
  let hh := mask (Block.shuffle (table current) xhi) (Block.shuffle (table high) ahi)
  toggle (mask hh (Block.shuffle (table low) alo)) (mask (fill 128) old)

def flush : Stream := fun i =>
  if i < 29 then 0xff else if i = 29 then 0xef else if i = 30 then 0xdf else 0xbf

theorem mix_at (x a b c : Stream) (i : Nat) :
    mix x a b c i = alarm (c i) (b i) (a i) (x i) := by
  have nib (z : Stream) : ((right (mask (fill 240) z) 4) i).toNat < 16 := by
    rw [upper,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    have := (z i).isLt
    omega
  have lo : ((mask a (fill 15)) i).toNat < 16 := by
    simp only [mask,fill,lower]
    omega
  unfold mix
  rw [mask_flip (fill 15) a]
  dsimp only [toggle,mask,union]
  have avgB : average (fill 31) b i = (b i >>> 1) + 16 := threshold b i 16 (by decide)
  have avgC : average (fill 15) c i = (c i >>> 1) + 8 := threshold c i 8 (by decide)
  rw [lookup current _ (nib x),lookup high _ (nib a),lookup low _ lo,
    upper,upper,avgB,avgC,BitVec.and_comm (fill 128 i)]
  unfold alarm masks
  rw [BitVec.and_comm (current _),BitVec.and_assoc,BitVec.and_comm (current _),← BitVec.and_assoc]
  rfl

def Reads (v : Stream) (p : Nat) (x a b c : Stream) :=
  ∀ i < 32, x i = v (p+i) ∧
    a i = lane start v (p+i) 0 ∧ b i = lane start v (p+i) 1 ∧ c i = lane start v (p+i) 2

theorem batch (law : LaneLaw) {v x a b c : Stream} {p : Nat}
    (loaded : Reads v p x a b c) :
    Clear (mix x a b c) ↔ Band (good v) p 32 := by
  apply forall_congr'
  intro i
  apply forall_congr'
  intro lt
  obtain ⟨hx,ha,hb,hc⟩ := loaded i lt
  rw [mix_at,hx,ha,hb,hc,law]
  rfl

theorem firstBatch {x v : Stream} (eq : ∀ i < 32, x i = v i) :
    Reads v 0 x (align x (permute x x 8) 15)
      (align x (permute x x 8) 14) (align x (permute x x 8) 13) := by
  intro i lt
  have prev (d : Nat) (short : d < 16) :
      align x (permute x x 8) (16-(d+1)) i = lane start v (0+i) d := by
    rw [track lt (by omega)]
    simp only [lane,Nat.zero_add,start]
    split
    · rw [if_pos (by omega),eq _ (by omega),Nat.sub_sub,Nat.add_comm 1]
    rw [if_neg (by omega)]
  exact ⟨by simpa using eq i lt,prev 0 (by decide),prev 1 (by decide),prev 2 (by decide)⟩

def load (v : Stream) (p : Nat) := Block.read32 v p

theorem loadBatch {v : Stream} {p : Nat} (lo : 3 ≤ p) :
    Reads v p (load v p) (load v (p-1)) (load v (p-2)) (load v (p-3)) := by
  intro i lt
  simp only [load,Block.read32,Block.readBytes,if_pos lt,lane,
    if_pos (by omega : 0 < p+i),if_pos (by omega : 1 < p+i),if_pos (by omega : 2 < p+i)]
  refine ⟨trivial,?_,?_,?_⟩ <;> congr 1 <;> omega

private theorem satZero (x y : Stream) (i : Nat) :
    saturate x y i = 0 ↔ (x i).toNat ≤ (y i).toNat := by
  rw [BitVec.toNat_eq]
  simp only [saturate,BitVec.toNat_ofNat,show (0 : Byte).toNat = 0 from rfl]
  have := (x i).isLt
  omega

theorem completion {v x : Stream} {n : Nat} (size : 32 ≤ n)
    (endAt : ∀ i < 32, x i = v (n-32+i)) :
    Clear (saturate x flush) ↔ Closed v n := by
  have last (j : Nat) (lt : j < 3) : lane start v n j = x (31-j) := by
    rw [endAt _ (by omega),lane,if_pos (by omega),show n-1-j = n-32+(31-j) by omega]
  unfold Closed Quiet
  rw [last 0 (by decide),last 1 (by decide),last 2 (by decide)]
  change _ ↔ (x 31).toNat < 192 ∧ (x 30).toNat < 224 ∧ (x 29).toNat < 240
  simp only [Clear,satZero]
  constructor
  · intro all
    have a : (x 31).toNat ≤ 191 := all 31 (by decide)
    have b : (x 30).toNat ≤ 223 := all 30 (by decide)
    have c : (x 29).toNat ≤ 239 := all 29 (by decide)
    omega
  intro done i hi
  by_cases lt : i < 29
  · simp only [flush,if_pos lt]
    have := (x i).isLt
    change _ ≤ 255
    omega
  have : i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases this with rfl|rfl|rfl
  · change _ ≤ 239
    omega
  · change _ ≤ 223
    omega
  · change _ ≤ 191
    omega

end Accelerando.Utf8
