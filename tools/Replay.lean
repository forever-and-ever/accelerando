import Accelerando
import Lean.Data.Json

open Accelerando Zen2 Lean

deriving instance FromJson for Pipe
deriving instance FromJson for Op

structure Sample where
  name : String
  table : Array Op
  path : Array Nat
  deriving FromJson

def replay (s : Sample) (sweep : List String) : IO Unit := do
  let mut ops := #[]
  for i in s.path do
    let some op := s.table[i]? | throw <| IO.userError s!"{s.name}: missing operation {i}"
    ops := ops.push op
  let tr := ops.toList
  if s.name == "rebuild" && tr != Raid5.trace then
    throw <| IO.userError "linked rebuild trace differs from the proven execution"
  let a := HotV1.measure tr
  let b := (Pipeline.profile 0 0).forecast tr
  let c := (Pipeline.profile 2 0).forecast tr
  let d := (Pipeline.profile 2 1 (some 1)).forecast tr
  let third := max b.cycles c.cycles
  let trials ← sweep.mapM fun mode => do
    match mode with
    | "hot-v2" =>
      pure ((List.range' 20 11 2).map fun n =>
        let p := {Pipeline.profile 0 0 with startGates := Pipeline.startGates {free := n}}
        p.price tr)
    | "hot-v3" =>
      pure ((List.range 5).map fun n => max b.cycles ((Pipeline.profile n 0).price tr))
    | "hot-v4" =>
      pure ((List.range 3).map fun lag => max third ((Pipeline.profile 2 lag (some 1)).price tr))
    | _ => throw (IO.userError "unknown clock")
  let detail := if sweep.isEmpty then (Pipeline.tariff.read tr).toList else trials.flatten
  let fields := [a.issued, a.loads, a.stores, a.cycles, a.span, b.cycles, b.span,
    third, max b.span c.span, max third d.cycles, max (max b.span c.span) d.span] ++ detail
  IO.println (String.intercalate " " (s.name :: fields.map toString))

def main (args : List String) : IO Unit := do
  let path::args := args | throw <| IO.userError "expected trace file"
  for line in ← IO.FS.lines path do
    let sample ← IO.ofExcept (Json.parse line >>= fromJson? (α := Sample))
    replay sample args
