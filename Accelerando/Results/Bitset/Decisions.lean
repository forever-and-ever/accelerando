import Accelerando.Results.Bitset.Online
import Lean.Data.Json

namespace Accelerando.Bitset.Spatial
open Joint Arbiter
open Lean (Json toJson)

/-- Names refer to the issue record (front, engine, ticket).
    A paired or scalar load takes an engine and a ticket on the
    same tick. RET can issue before older memory operations finish. -/
private def step (p : Phase) (t : Nat) : Json :=
  let offers := (V3.Queue.source (color p)).arrivals (track .scalar)
  let c := controller (machine .ports p).supply
  let input := feed offers
  Json.mkObj [("tick",toJson t),
    ("arrival",toJson (input t).length),
    ("pending",toJson (c.state input (t+1)).waiting.length),
    ("issued",toJson ((c.issue input t).map Prod.fst))]

def decisions : Json := Json.mkObj ((List.finRange 8).flatMap fun a =>
  (List.finRange 8).map fun b =>
    (toString a.val ++ toString b.val,toJson ((List.range 7).map (step (a,b)))))

end Accelerando.Bitset.Spatial
