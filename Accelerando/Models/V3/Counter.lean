import Accelerando.Schedule.Radix
import Accelerando.Models.V3.Issue

namespace Accelerando.V3

def index : Unit → Nat
  | .load => 0
  | .address => 1
  | .result => 2
  | .pair => 3
  | .store => 4
  | .data => 5
  | .simple => 6
  | .multi => 7
  | .v0 => 8
  | .v1 => 9
  | .v2 => 10
  | .v3 => 11
  | .branch => 12
  | .dispatch => 13
  | .loadsIn => 14
  | .branchesIn => 15
  | .setup => 16
  | .bank b => 17+b

def position (r : Unit) (t : Nat) := 25*t + index r

end Accelerando.V3
