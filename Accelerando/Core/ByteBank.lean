import Std

namespace Accelerando.ByteBank

abbrev Memory := Nat → BitVec 8

def write (out : Memory) (start width : Nat) (v : Memory) : Memory :=
  fun j => if start ≤ j ∧ j < start + width then v (j-start) else out j

end Accelerando.ByteBank
