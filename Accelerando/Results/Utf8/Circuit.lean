import Accelerando.Specs.Utf8

namespace Accelerando.Utf8
open Stencil

/-- Tables in index order, expressed by their runs of equal masks.
    Bit 0 tags adjacent tails. The other bits are unconditional errors. -/
def high (i : Byte) : Byte :=
  if i < 8 then 0x80 else if i < 12 then 1 else if i = 12 then 6
  else if i = 13 then 2 else if i = 14 then 0x1a else 0x62

def low (i : Byte) : Byte :=
  if i = 0 then 0xaf else if i = 1 then 0x87 else if i < 4 then 0x83
  else if i = 4 then 0xc3 else if i = 13 then 0xf3 else 0xe3

def current (i : Byte) : Byte :=
  if i < 8 then 2 else if i = 8 then 0xad else if i = 9 then 0xcd
  else if i < 12 then 0xd5 else 2

def masks (a x : Byte) :=
  high (a >>> 4) &&& low (a &&& 0x0f) &&& current (x >>> 4)

def correction (c b : Byte) : Byte :=
  let k := (b >>> 1) + 128
  let y := if k < c then c else k
  if (239 : Byte).slt y then 255 else 0

def alarm (c b a x : Byte) := masks a x + correction c b

def LaneLaw := ∀ h x, alarm (h 2) (h 1) (h 0) x = 0 ↔ Test h x

def gateTail (x : Byte) := 0x80 ≤ x ∧ x < 0xc0

def gate (c b a x : Byte) :=
  if 0xe0 ≤ b ∨ 0xf0 ≤ c then gateTail a ∧ gateTail x
  else if a < 0xc0 then ¬ gateTail x
  else 0xc2 ≤ a ∧ a ≤ 0xf4 ∧ gateTail x ∧
    (a = 0xe0 → 0xa0 ≤ x) ∧ (a = 0xed → x < 0xa0) ∧
    (a = 0xf0 → 0x90 ≤ x) ∧ (a = 0xf4 → x < 0x90)

/-- The only remaining obligation ranges over four *independent* bytes.
    In particular no unproved prefix invariant is given to a solver. -/
def Query := ∀ c b a x, alarm c b a x = 0 ↔ gate c b a x

theorem reduce (proof : Query) : LaneLaw := by
  intro h x
  rw [proof]
  unfold Test Pair Tail gate gateTail
  simp only [BitVec.le_def,BitVec.lt_def,BitVec.toNat_eq]
  rfl

end Accelerando.Utf8
