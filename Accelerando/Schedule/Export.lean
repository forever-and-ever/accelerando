import Accelerando.Schedule.Train
import Lean.Data.Json

namespace Accelerando.Joint
open Lean (Json toJson)

abbrev Assignment := List (Nat × Nat)

variable {R : Type}

/-- Keep extra assignments visible to the length check. Bad job and
    route indices select a zero-duration route, never a legal one. -/
def assign (jobs : List (Job R)) (marks : Assignment) : Plan R :=
  marks.zipIdx.map fun ((start,via),i) =>
    let chosen := jobs[i]?.bind fun j => j.routes[via]?
    ⟨start,chosen.getD ⟨0,[]⟩⟩

def batch (jobs : List (Job R)) (marks : List Assignment) : Train R :=
  marks.map (assign jobs)

/-- Search interchange for stationary targets. Only the replay against
    the original model is authoritative. -/
def describe [DecidableEq R] (name : R → String) (rate : R → Nat)
    (jobs : List (Job R)) : Json :=
  let units := (jobs.flatMap fun j =>
    j.routes.flatMap fun r => r.uses.map Draw.unit).eraseDups
  let edge := fun (e : Edge) => Json.mkObj [
    ("source",toJson e.source),("finish",toJson (e.anchor == .finish)),
    ("lag",toJson e.lag),("back",toJson e.back)]
  let draw := fun (u : Draw R) => Json.mkObj [
    ("unit",toJson (name u.unit)),("tick",toJson u.tick),("amount",toJson u.amount)]
  let route := fun (r : Route R) => Json.mkObj [
    ("duration",toJson r.duration),("uses",toJson (r.uses.map draw))]
  let job := fun (j : Job R) => Json.mkObj [
    ("release",toJson j.release),("needs",toJson (j.needs.map edge)),
    ("routes",toJson (j.routes.map route))]
  Json.mkObj [("supply",Json.mkObj (units.map fun r => (name r,toJson (rate r)))),
    ("jobs",toJson (jobs.map job))]

end Accelerando.Joint
