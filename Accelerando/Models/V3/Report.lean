import Accelerando.Models.V3.Packets
import Accelerando.Schedule.Export

namespace Accelerando.V3

def Unit.label (u : Unit) : String :=
  match u with
  | .bank n => "bank" ++ toString n
  | _ => ((reprStr u).splitOn ".").getLast!

/-- Packet setup, not the beat count, measures address generation in banks-v1. -/
def Packets.graph (p : Issue) :=
  Joint.describe (fun r => if r = .address then "beats" else Unit.label r) (Packets.supply p)

end Accelerando.V3
