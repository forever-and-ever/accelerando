import Accelerando.Results.Fold.Emit
import Accelerando.Results.Fold.Hedge
import Accelerando.Schedule.Export

namespace Accelerando.Fold.Receipt
open AArch64 Harvest Words Joint V3.Scalar
open Lean (Json toJson)

private def label {A : Type} [Repr A] (x : A) :=
  ((reprStr x).splitOn ".").getLast!

/-- All data for the joint audit and for reproducing oldest-ready
    choices. The receipts are displays, not the proof terms. -/
private def plan (n : Nat) (d : Deck n) (p : V3.Scalar.Plan)
    (rules : Model V3.Scalar.Trace V3.Unit) : Json := Id.run do
  let tr := trace d
  let dt := elapsed p
  let jobs := rules.lower tr
  let starts := (jobs.zip p).map fun (j,s) => (s.start,j.routes.idxOf s.route)
  let steps := d.events.map fun e => Json.mkObj [
    ("form",toJson (label e.node.form)),("from",toJson e.node.refs),
    ("words",toJson (e.rows.map Fin.val))]
  return Json.mkObj [
    ("ticks",toJson dt),("transmission",toJson (tr.script.answer.arrival (due tr.path (backend tr p)))),
    ("steps",toJson steps),("graph",describe label (fun u => rules.supply u 0) jobs),
    ("placements",toJson starts)]

def audit (profile : V3.Issue) (n : Nat) (op : Op) (branch : Bool) (code : List Nat) : Option Json := do
  let d ← readback n branch code
  let p ← Arbiter.result (engine profile) V3.Relay.source (trace d) 40
  guard (settled profile op (elapsed p) d)
  return plan n d p (engine profile)

def triad (n : Nat) (op : Op) (branch : Bool) (code : List Nat) : Option Json := do
  let d ← readback n branch code
  let p ← Arbiter.result V3.Triple.engine V3.Relay.source (trace d) 40
  guard (complete op d.root && valid d && V3.Triple.reaches (trace d) (elapsed p))
  return plan n d p V3.Triple.engine

def hedge (op : Op) (code : List Nat) :=
  [false,true].map fun odd =>
    let branch := arm Hedge.size code (pc Hedge.size odd)
    Json.mkObj [("ports",toJson (audit .ports 16 op true branch)),
      ("triad",toJson (triad 16 op true branch))]

def schedule (z : Size) := audit .ports z.n

def line (z : Size) (op : Op) (code : List Nat) (pair scalar : List Nat) := Json.mkObj [
  ("op",toJson (label op)),("count",toJson z.n),("minimum",toJson z.latency),
  ("even",toJson (schedule z op true (arm z code 1))),
  ("odd",toJson (schedule z op true (arm z code z.landing))),
  ("split",toJson (schedule z op false (arm z code 1))),
  ("pair",toJson (schedule z op false pair)),("scalar",toJson (schedule z op false scalar))]

end Accelerando.Fold.Receipt
