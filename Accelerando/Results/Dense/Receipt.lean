import Accelerando.Results.Dense.Optimal
import Lean.Data.Json

namespace Accelerando.Dense.Receipt
open AArch64.Panel Joint V3.Weave
open Lean (Json toJson)

private def unit (u : V3.Unit) : String :=
  match u with
  | .bank n => "bank" ++ toString n
  | _ => ((reprStr u).splitOn ".").getLast!

private def kinds := [Kind.left,.right,.mix,.write]

private def label : Kind → String
  | .left => "A"
  | .right => "B"
  | .mix => "op"
  | .write => "store"

private def stages : Part → String
  | .enter => "movz"
  | .add x => "add x" ++ toString x
  | .sub => "subs"
  | .branch => "b.ne"
  | .leave => "ret"
  | .beat k i => label k ++ toString i

private def start (s : Slot V3.Unit) := Json.mkObj [
  ("start",toJson s.start), ("duration",toJson s.route.duration),
  ("reservations", toJson (s.route.uses.map fun d => unit d.unit))]

/-- The 3-panel dispatch rhythm and 12-pair data motif suffice even
    for the largest specialization. Do not materialize a giant DAG. -/
def schedule : Json :=
  let slots := controllers.plan ++ fabric.plan
  let units := (slots.flatMap fun s => s.route.uses.map Draw.unit).eraseDups
  let control := (parts [] true true).map fun v =>
    (stages v,start (seat (uniformPhase 0) 0 v))
  let data := kinds.map fun k =>
    (label k,toJson ((List.range 24).map fun z => start (serviceSlot k z)))
  let front := (parts sweep true true).map fun v =>
    Json.mkObj [("key",toJson (stages v)),("dispatch",toJson (door v))]
  Json.mkObj [("supply",Json.mkObj (units.map fun u => (unit u,toJson (supply u 0)))),
    ("panel",toJson front),("control",Json.mkObj control),("motif",Json.mkObj data)]

def certificate (n : Nat) := Json.mkObj [
  ("bytes",toJson (512*n)),("ticks",toJson (64*n)),("calls",toJson (origins n).length),
  ("latency_min",toJson ((64*n+2)/3+3)),("latency_max",toJson (horizon n)),
  ("calendar",schedule)]

end Accelerando.Dense.Receipt
