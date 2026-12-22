import Accelerando.ISA.AArch64.Shove

namespace Accelerando.Prep
open AArch64 (Memory write)
open AArch64.AAPCS64 (abi)
open AArch64.Tile (Entry base)

/-- An admitted placement: 64 source rows of 64 bytes at pitch s and
    8192 destination bytes. Bytes between rows are not readable. -/
structure Tract where
  d : Nat
  p : Nat
  s : Nat
  aligned : d % 64 = 0
  pitch : 64 ≤ s
  room : p + 63*s + 64 < 2^64 ∧ d + 8192 < 2^64
  apart : p + 63*s + 64 ≤ d ∨ d + 8192 ≤ p

namespace Tract
variable (t : Tract)

def rights : AArch64.Shove.Rights where
  read a := ∃ y < 64, t.p + y*t.s ≤ a ∧ a < t.p + y*t.s + 64
  write a := t.d ≤ a ∧ a < t.d + 8192

/-- Little-endian byte j of the halfwords 16·pixel, rows packed. -/
def answer (old : Memory) (j : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (16 * (old (t.p + j/2/64*t.s + j/2%64)).toNat / 256^(j%2))

def render (old : Memory) : Memory := write old t.d 8192 (t.answer old)

theorem row_end {y : Nat} (h : y < 64) : t.p + y*t.s + 64 ≤ t.p + 63*t.s + 64 :=
  Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right t.s (Nat.le_of_lt_succ h)) _) _

theorem answer_at (old : Memory) {y c k : Nat} (h : c + k/2 < 64) :
    t.answer old (128*y + 2*c + k) =
      BitVec.ofNat 8 (16 * (old (t.p + y*t.s + (c + k/2))).toNat / 256^(k%2)) := by
  have row : (128*y + 2*c + k)/2/64 = y := by omega
  have col : (128*y + 2*c + k)/2%64 = c + k/2 := by omega
  have byte : (128*y + 2*c + k)%2 = k%2 := by omega
  rw [answer,row,col,byte]

end Tract

/-- dav1d's seven arguments. The W registers constrain only their low halves. -/
def contract (t : Tract) : Contract Entry := abi.protect Call.regs
  ⟨fun s => base s.regs 0 = t.d ∧ base s.regs 1 = t.p ∧ base s.regs 2 = t.s ∧
      (∀ i ∈ [3,4], base s.regs i % 2^32 = 64) ∧ ∀ i ∈ [5,6], base s.regs i % 2^32 = 0,
    fun s u => u.data = t.render s.data⟩

end Accelerando.Prep
