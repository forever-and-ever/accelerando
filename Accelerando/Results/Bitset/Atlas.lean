import Accelerando.Results.Bitset.Grid

namespace Accelerando.Bitset.Spatial.Atlas
open Joint
open Lean (Json toJson)
open V3.Packets

private def label (unit : V3.Unit) : String :=
  match unit with
  | .bank i => "bank" ++ toString i
  | .address => "beats"
  | u => ((reprStr u).splitOn ".").getLast!

def solo : Body → Assignment
  | .scalar => scalar 6 6
  | .paired => stock 0 0 0 1 1 7 9

def delay : Body → Nat
  | .scalar => 7
  | .paired => 11

private def body (p : Phase) (b : Body) :=
  let t := track b.kernel
  let g := (machine .ports p).lower t
  let per := b.per p
  Json.mkObj [("latency",toJson (delay b)),("ticks",toJson per),("calls",toJson (b.copies p)),
    ("solo",toJson (solo b)),("train",toJson (b.stream p)),
    ("loop_ticks",toJson (per * (12 / b.copies p))),
    ("graph",describe label (supply .ports) g)]

private def names (p : Phase) : Json :=
  let name := match tier p with
    | .clear => "clear"
    | .double => "double"
    | .triple => "triple"
  Json.mkObj [("overlap",toJson name),("scalar",body p .scalar),("stock",body p .paired)]

def atlas := Json.mkObj [
  ("control",describe label (supply .ports) Body.tailJobs),
  ("phases",Json.mkObj ((List.finRange 8).flatMap fun a => (List.finRange 8).map fun b =>
    (toString a.val ++ toString b.val,names (a,b))))]

end Accelerando.Bitset.Spatial.Atlas
