import Accelerando.Core.LexCost
import Accelerando.Validation.Ranking
import Lean.Data.Json

open Accelerando Validation Lean

structure Entry where
  name : String
  ticks : Nat
  price : Nat
  work : Array Nat
  deriving FromJson, DecidableEq

structure Launch where
  label : String
  entries : List Entry
  instructionIndex : Option Nat := none
  deriving FromJson

private def validName (s : String) :=
  !s.isEmpty && !s.contains '\t' && !s.contains '\n' && !s.contains '\r'

def report (label basis : String) (xs : List Entry) (profile r : Entry → Entry → Prop)
    [DecidableRel profile] [DecidableRel r] : IO Unit := do
  let some (a, b) := worst xs Entry.ticks r | do
    IO.println s!"{label}\t{basis}\t-\t-\t-\t-\t-"
    return
  let relation :=
    match decide (profile a b), decide (profile b a) with
    | true, true => "equal"
    | true, false => "lower"
    | false, true => "higher"
    | false, false => "mixed"
  IO.println s!"{label}\t{basis}\t{relation}\t{a.name}\t{b.name}\t{a.ticks}\t{b.ticks}"

def rank (launch : Launch) : IO Unit := do
  let xs := launch.entries
  let tag := launch.label
  let some first := xs.head? | throw (IO.userError s!"{tag}: empty launch")
  let n := first.work.size
  if !validName tag || n < 2 ||
      xs.any (fun x => !validName x.name || x.ticks == 0 || x.work.size != n) ||
      (xs.map Entry.name).eraseDups.length != xs.length then
    throw (IO.userError s!"{tag}: inconsistent observations")
  if let some i := launch.instructionIndex then
    if i < 2 || i ≥ n then throw (IO.userError s!"{tag}: invalid instruction index")
  let axes := fun (x : Entry) (i : Fin n) => x.work[i.val]!
  let profile := NoMore axes
  if xs.any fun a => xs.any fun b => decide (profile a b) && a.price > b.price then
    throw (IO.userError s!"{tag}: profile order contradicts clock")
  let ties := minima Entry.price xs
  let kept := frontier profile ties
  report tag "ties" ties profile (fun a b => a.price = b.price)
  report tag "choice" xs profile (fun a _ => a ∈ ties)
  report tag "frontier" xs profile (fun a _ => a ∈ kept)
  if let some i := launch.instructionIndex then
    let fewest := minima (prioritize Entry.price (fun x => x.work[i]!)) xs
    let shortlist := frontier profile fewest
    report tag "instructions" xs profile (fun a _ => a ∈ fewest)
    report tag "shortlist" xs profile (fun a _ => a ∈ shortlist)
  report tag "clock" xs profile (fun a b => a.price ≤ b.price)
  report tag "transfers" xs profile (NoMore fun x (i : Fin 2) => x.work[i.val]!)
  report tag "profile" xs profile profile

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected launch file")
  let lines ← IO.FS.lines file
  if lines.isEmpty then throw (IO.userError "empty launch file")
  for line in lines do
    rank (← IO.ofExcept (Json.parse line >>= fromJson?))
