import Std

namespace Accelerando.ISA.Lanes

abbrev Byte := BitVec 8
abbrev Vector := Nat → Byte

def saturate (x y : Vector) : Vector := fun i => BitVec.ofNat 8 ((x i).toNat - (y i).toNat)
def equal (x y : Vector) : Vector := fun i => if x i = y i then 255 else 0
def splat (bytes : Nat) (x : Vector) : Vector := fun i => x (i % bytes)

def pack (n : Nat) (p : Nat → Bool) : BitVec n :=
  (BitVec.ofBoolListLE ((List.range n).map p)).cast (by simp)

def firstSet {n : Nat} (bits : BitVec n) :=
  (List.finRange n).findIdx fun i => bits.getLsbD i.val

variable {n : Nat} {p : Nat → Bool}

theorem packed {j : Nat} (h : j < n) : (pack n p).getLsbD j = p j := by
  unfold pack
  rw [BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE]
  simp [List.getD,h]

theorem first_packed (n : Nat) (p : Nat → Bool) :
    firstSet (pack n p) = (List.finRange n).findIdx (fun i => p i.val) := by
  have same : (fun i : Fin n => (pack n p).getLsbD i.val) = fun i => p i.val :=
    funext fun i => packed i.isLt
  unfold firstSet
  rw [same]

theorem all_clear (b : BitVec n) : b = 0 ↔ firstSet b = n := by
  unfold firstSet
  have h : (List.finRange n).findIdx (fun i => b.getLsbD i.val) = n ↔
      ∀ i : Fin n, b.getLsbD i.val = false := by
    simpa using (List.findIdx_eq_length (xs := List.finRange n)
      (p := fun i => b.getLsbD i.val))
  rw [h]
  constructor
  · rintro rfl j
    simp
  intro off
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simpa using off ⟨i,hi⟩

end Accelerando.ISA.Lanes
