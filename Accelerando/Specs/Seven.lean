import Accelerando.Core.Overlap
import Accelerando.Specs.Scan

namespace Accelerando.Scan
open Stencil

def Seven (m : Memory) (a n : Nat) := ∀ i < n, (m (a+i)).toNat < 128

variable {m : Memory} {a n k i : Nat}

theorem ascii_iff : ascii a n m = true ↔ Seven m a n := by
  simp only [ascii,decide_eq_true_eq,miss,high,decide_eq_false_iff_not,Nat.not_le,Seven]
  exact ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i.val i.isLt⟩

theorem chop : Seven m a (n+k) ↔ Seven m a n ∧ Seven m (a+n) k :=
  (adjacent (p:=fun j => (m j).toNat < 128)).symm

theorem Seven.within (ok : Seven m a n) (lo : a ≤ i) (hi : i+k ≤ a+n) : Seven m i k := by
  intro j h
  simpa only [Nat.add_sub_of_le (by omega : a ≤ i+j)] using ok (i+j-a) (by omega)

theorem byte (x : Byte) : x.toNat < 128 ↔ x.msb = false := by
  rw [BitVec.msb_eq_decide,decide_eq_false_iff_not,Nat.not_le]

def NoSign (n : Nat) (v : Memory) := ∀ i < n, (v i).toNat < 128

theorem merge (x y : Memory) :
    NoSign n (fun i => x i ||| y i) ↔ NoSign n x ∧ NoSign n y := by
  simp only [NoSign,byte,BitVec.msb_or,Bool.or_eq_false_iff,forall_and]

end Accelerando.Scan
