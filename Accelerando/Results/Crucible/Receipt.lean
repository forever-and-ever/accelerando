import Accelerando.Bounds.Tariffs
import Accelerando.Results.Crucible.Colours
import Accelerando.Results.Crucible.Hammer
import Accelerando.Results.Crucible.Separation
import Accelerando.Results.Crucible.Release
import Lean.Data.Json

namespace Accelerando.Crucible
open Lean (Json toJson)

def tileReceipt (b : Nat) : Json :=
  let first := decide (b%2 = 1)
  let test := decide (b/2%2 = 1)
  let last := decide (b/4 = 1)
  let z := Rhythm.fixed first test last
  let xs := Rhythm.bar first test last
  let rows := xs.zipWith (fun u a =>
    [a.enter,a.issue,a.issue+a.op.execute.duration,u.mints,u.writes,u.paired.toNat]) z
  Json.mkObj [
    ("first",toJson first), ("test",toJson test), ("last",toJson last),
    ("jobs",toJson rows)]

def receipt := toJson ((List.range 8).map tileReceipt)

end Accelerando.Crucible
