import Accelerando.Models.Flow

namespace Accelerando.NeoverseV3.HotV1

def loads : Resource Op := ⟨Op.reads, 3, by decide⟩
def stores : Resource Op := ⟨Op.writes, 2, by decide⟩

def profile : Flow.Profile where
  packing := {
    width := 10, restrictedWidth := 4
    restricted := fun op => op.pipe == .integer || op.pipe == .branch }
  timing := {
    load := fun _ => 6, forward := fun _ => 6
    execute := fun op =>
      if op.pipe == .move && op.reads != 0 && op.writes == 0 then 0
      else if op.pipe == .vector || (op.vectorOperand && op.writes != 0) then 2 else 1 }
  resources := [
    loads, stores,
    {units := fun op => op.reads + op.writes, rate := 4},
    {units := fun op => (op.pipe == .vector).toNat +
        (if op.isVector then op.writes else 0), rate := 4},
    {units := fun op => (op.pipe == .branch).toNat, rate := 3},
    {units := fun op => max 1 (op.reads + op.writes), rate := 10}]

def price := profile.price

theorem readLaw : Capacity Op.reads price 3 := fun tr =>
  Nat.le_trans (loads.capacity tr)
    (Nat.mul_le_mul_left 3 (profile.covers (r := loads) (by simp [profile]) tr))

theorem writeLaw : Capacity Op.writes price 2 := fun tr =>
  Nat.le_trans (stores.capacity tr)
    (Nat.mul_le_mul_left 2 (profile.covers (r := stores) (by simp [profile]) tr))

end Accelerando.NeoverseV3.HotV1
