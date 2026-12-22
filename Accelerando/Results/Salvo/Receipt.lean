import Accelerando.Models.V3.Report
import Accelerando.Results.Salvo.Optimal

namespace Accelerando.Salvo.Receipt
open Joint
open Lean (Json toJson)

def point (swap : Bool) (o : Order) : Json :=
  let deliveries := (schedule swap o).map fun (origin,times) => Json.mkObj [
    ("origin",toJson origin),("placements",toJson (expand times))]
  Json.mkObj [
    ("deadline",toJson o.target.latency),("ticks",toJson o.target.ticks),
    ("calls",toJson o.target.calls),
    ("responses",toJson ((Salvo.deliveries swap o).map fun r => elapsed r.plan)),
    ("deliveries",toJson deliveries)]

def surface (swap : Bool) := Json.mkObj [
  ("phase",toJson [(phase swap).1.val,(phase swap).2.val]), ("graph",V3.Packets.graph .ports (jobs swap)),
  ("curve",toJson ([Order.solo,.tight,.tempo,.flood].map (point swap)))]

def certificate := Json.mkObj [
  ("operations",toJson (track.ops.map fun n => ((reprStr n.form).splitOn ".").getLast!)),
  ("packets",toJson (track.groups.map fun g => g.beats)),
  ("layouts",toJson [surface false, surface true])]

end Accelerando.Salvo.Receipt
