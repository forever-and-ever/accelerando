import Accelerando.Results.Lathe.Edge
import Lean.Data.Json

namespace Accelerando.Lathe
open Lean (Json toJson)
open Joint Zen2.Mill

def rows (z : Script) := toJson (z.map fun b =>
  [b.enter,b.issue,b.back.finish,meter Port.read b.back,meter Port.write b.back])

def four (p : Clang.Phase) := toJson ((List.range 4).map fun n =>
  rows (Clang.fixed p (n%2 == 1) (n/2 == 1)))

def receipt := Json.mkObj [
  ("lathe",toJson [rows (fixed false),rows (fixed true)]),
  ("early",four .open),("late",four .close),("separate",four .solo)]

end Accelerando.Lathe
