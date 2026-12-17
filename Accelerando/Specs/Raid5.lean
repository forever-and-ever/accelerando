import Std

namespace Accelerando.Raid5

abbrev Octet := BitVec 8
abbrev Memory := Nat → Octet

def rebuild (x : Memory) (i : Nat) :=
  x i ^^^ x (4096+i) ^^^ x (8192+i) ^^^ x (12288+i)

abbrev Page := Fin 4096 → Octet

def answer (x : Memory) : Page := fun j => rebuild x j

end Accelerando.Raid5
