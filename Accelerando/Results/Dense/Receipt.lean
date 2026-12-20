import Accelerando.Models.V3.Report
import Accelerando.Results.Dense.Batch
import Lean.Data.Json

namespace Accelerando.Dense.Receipt
open AArch64.Panel Joint V3.Weave
open Lean (Json toJson)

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
  ("reservations", toJson (s.route.uses.map fun d => d.unit.label))]

/-- The 3-panel dispatch rhythm and 12-pair data motif suffice even
    for the largest specialization. Do not materialize a giant DAG. -/
def calendarOf (sequence : List Part) (enter : Part → Nat) (lag : Nat) : Json :=
  let slots := controllers.plan ++ fabric.plan
  let units := (slots.flatMap fun s => s.route.uses.map Draw.unit).eraseDups
  let control := (parts [] true true).map fun v =>
    (stages v,start ((seat (uniformPhase 0) 0 v).delay lag))
  let data := kinds.map fun k =>
    (label k,toJson ((List.range 24).map fun z => start ((serviceSlot k z).delay lag)))
  let front := sequence.map fun v =>
    Json.mkObj [("key",toJson (stages v)),("dispatch",toJson (enter v))]
  Json.mkObj [("supply",Json.mkObj (units.map fun u => (u.label,toJson (supply u 0)))),
    ("panel",toJson front),("control",Json.mkObj control),("motif",Json.mkObj data)]

def receipt (n lag upper : Nat) (table : Json) := Json.mkObj [
  ("response_max",toJson (response n + lag)),
  ("releases",toJson ((origins n).map beginAt)),
  ("bytes",toJson (512*n)),("ticks",toJson (64*n)),("calls",toJson (origins n).length),
  ("latency_min",toJson ((64*n+2)/3+3)),("latency_max",toJson upper),
  ("calendar",table)]

def certificate (n : Nat) :=
  receipt n 0 (horizon n) (calendarOf (parts sweep true true) door 0)

def linked (n : Nat) (d : Deck) :=
  receipt n 5 (response n+5) (calendarOf (Strip.full d.order) (Strip.ticket d.order) 5)

private def instruction : Fork.Gate → String
  | .left => "eor x3"
  | .right => "eor x4"
  | .first => "tbnz"
  | .second => "tbz"
  | .go => "b"
  | .pad | .pad' => "nop"

private def arm (code : List Nat) (j : Fin 4) : Json :=
  let pc := Fork.landing j
  let seq := (scan (Fork.leaf code (pc+2))).order
  Json.mkObj [("landing",toJson (4*pc)),("leaf",toJson (4*pc+8)),
    ("schedule",calendarOf (Strip.full seq) (fun v => 1+Strip.ticket seq v) 6)]

def selector (n : Nat) (images : List (String × List Nat)) :=
  let steps := Fork.header.order.map fun i => Json.mkObj [
    ("instruction",toJson (instruction i)),("dispatch",toJson (Fork.stage i).enter),
    ("issue",start (Fork.stage i).issue)]
  let arms := images.map fun (op,code) => (op,toJson ((List.finRange 4).map (arm code)))
  receipt n 6 (response n+6) (Json.mkObj [("header",toJson steps),("arms",Json.mkObj arms)])

end Accelerando.Dense.Receipt
