import Accelerando.Bounds.Dirty
import Accelerando.Results.Widen.Function

namespace Accelerando.Widen.Slice
open ByteBank (Memory write)
open AArch64.Tile (Entry)

variable (x : Slice)

/-- The adversary never needs to choose the source. Change just the
    destination, retaining registers and every byte outside it. -/
def poison (m : Memory) : Memory :=
  write m x.d (x.n*x.mode.dst) fun i => if x.answer m i = 0 then 1 else 0

theorem stable (m : Memory) (j : Nat) (outside : j < x.d ∨ x.d+x.n*x.mode.dst ≤ j) :
    x.poison m j = m j := if_neg (by omega)

theorem hostile (m : Memory) :
    Dirty x.d (x.n*x.mode.dst) (x.poison m) (x.render (x.poison m) x.n) := by
  intro i hi
  have same : x.answer (x.poison m) i = x.answer m i := by
    apply x.mode.localize _ _ _ _ hi
    intro j hj
    have := x.separate
    exact x.stable _ _ (by omega)
  rw [render,write,if_pos (by omega),Nat.add_sub_cancel_left,same,poison,write,if_pos (by omega),
    Nat.add_sub_cancel_left]
  split
  · next h => rw [h]; decide
  · next h => exact Ne.symm h

def arms (m : Memory) : Entry :=
  ⟨{ AArch64.Tile.caller with
      x := fun j => BitVec.ofNat 64 (if j = 0 then x.p else if j = 1 then x.n else x.d) },m⟩

theorem entry (m : Memory) : (contract x).pre (x.arms m) := by
  have p : x.p < 2^64 := by have := x.room; omega
  have d : x.d < 2^64 := by have := x.room; omega
  exact ⟨⟨show (0x1000000 : BitVec 64).toNat % 16 = 0 by decide,rfl⟩,Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt x.inRange,Nat.mod_eq_of_lt d⟩

theorem dirty (s : Entry) (valid : (contract x).pre s) :
    ∃ v, (contract x).pre v ∧ v.regs = s.regs ∧
      (∀ j, j < x.d ∨ x.d+x.n*x.mode.dst ≤ j → v.data j = s.data j) ∧
      Dirty x.d (x.n*x.mode.dst) v.data (x.render v.data x.n) :=
  ⟨{s with data := x.poison s.data},valid,rfl,x.stable _,x.hostile _⟩

end Accelerando.Widen.Slice
