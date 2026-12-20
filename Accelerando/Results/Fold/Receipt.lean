import Accelerando.Results.Fold.Online
import Accelerando.Schedule.Export

namespace Accelerando.Fold.Receipt
open AArch64 Harvest Words Joint V3.Scalar
open Lean (Json toJson)

private def label {A : Type} [Repr A] (x : A) :=
  ((reprStr x).splitOn ".").getLast!

/-- All data for the joint audit and for reproducing oldest-ready
    choices. The receipts are displays, not the proof terms. -/
def schedule (z : Size) (op : Op) (branch : Bool) (code : List Nat) : Option Json := do
  let d ← readback z.n branch code
  let tr := trace d
  let p ← V3.Relay.placed tr 40
  let dt := elapsed p
  guard (paid op dt d)
  let jobs := physical.lower tr
  let starts := (jobs.zip p).map fun (j,s) => (s.start,j.routes.idxOf s.route)
  let steps := d.events.map fun e => Json.mkObj [
    ("form",toJson (label e.node.form)),("from",toJson e.node.refs),
    ("words",toJson (e.rows.map Fin.val))]
  return Json.mkObj [
    ("ticks",toJson dt),("transmission",toJson (tr.script.answer.arrival (due tr.path (backend tr p)))),
    ("steps",toJson steps),("graph",describe label (V3.rate .ports) jobs),
    ("placements",toJson starts)]

def line (z : Size) (op : Op) (code : List Nat) (pair scalar : List Nat) := Json.mkObj [
  ("op",toJson (label op)),("count",toJson z.n),("minimum",toJson z.latency),
  ("even",toJson (schedule z op true (arm z code 1))),
  ("odd",toJson (schedule z op true (arm z code z.landing))),
  ("split",toJson (schedule z op false (arm z code 1))),
  ("pair",toJson (schedule z op false pair)),("scalar",toJson (schedule z op false scalar))]

end Accelerando.Fold.Receipt
