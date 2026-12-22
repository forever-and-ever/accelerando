import Accelerando.Core.Overlap
import Accelerando.Specs.Utf8

namespace Accelerando.Utf8
open Stencil

abbrev Stream := Nat → Byte

def good (v : Stream) (i : Nat) := Test (lane start v i) (v i)
def Seen (v : Stream) (n : Nat) := Band (good v) 0 n
def Closed (v : Stream) (n : Nat) := Quiet (lane start v n)

theorem boundary (v : Stream) (n : Nat) :
    Valid (block n v) ↔ Seen v n ∧ Closed v n := by
  rw [← recognizes,Complete,Accepts,parallel,advance]
  simp only [Seen,Band,Nat.zero_add,good,Closed]

theorem zero (h : Past Byte) : Test h 0 ↔ Quiet h := by
  have no : ¬ Tail 0 := by unfold Tail; decide
  have bad : ¬ Pair (h 0) 0 := fun h => no h.2.2.1
  unfold Test Quiet
  split
  · exact ⟨fun t => (no t.2).elim,by omega⟩
  split
  · exact ⟨by omega,fun _ => no⟩
  exact ⟨fun t => (bad t).elim,by omega⟩

theorem extend {n w : Nat} {v : Stream} (le : n ≤ w) :
    Valid (block w (pad 0 n v)) ↔ Valid (block n v) := by
  rw [padded le,← recognizes,← recognizes]
  exact trailing 0 zero (by
    intro h q
    simp only [Quiet,push,show (0 : Byte).toNat = 0 from rfl] at *
    omega) ..

end Accelerando.Utf8
