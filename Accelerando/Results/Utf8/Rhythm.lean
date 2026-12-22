import Accelerando.Results.Utf8.Auto
import Accelerando.Models.Zen2.Weir
import Accelerando.Schedule.Relay

namespace Accelerando.Utf8.Hot
open Joint Joint.Scoreboard Joint.Overhang Zen2 Zen2.Weir X86.Vex

/-- A fresh register context every call, but continuous port occupancy.
    Phase B inherits one pending load in its first load pair. -/
def pitch (phase last : Bool) := 8 + (phase && last).toNat
def next (phase last : Bool) := if last then !phase else phase
def cap (r : Port) := supply r 0

def prepare (first : Bool) := if first then Guard.entry else []
def stem (first last : Bool) :=
  prepare first ++ Guard.test ++ if last then Guard.yes else Guard.stride

def tapeOf (ops : List Op) : Tape := ops.flatMap fun op => decode op false .quiet
def core (ops : List Op) := Station.core (tapeOf ops)

def timing (phase first last : Bool) : List (Nat × Nat) :=
  let header := if first then [(0,0),(0,1)] else []
  let pairs := (List.range 16).flatMap fun i =>
    let enter := (i+1)/4
    let issue := 3 + (i+phase.toNat)/2
    [(enter,issue)] ++ if i < 2 then [] else [(enter,issue+5)]
  header ++ pairs ++ [(4,17),(4,18),(4,21),(4,22),(5,5),(5,7)] ++
    if last then [(5,7),(5,18),(5,11)] else [(5,5),(5,6),(5,8)]

def tile (phase first last : Bool) :=
  Station.tile (tapeOf (stem first last)) (timing phase first last)

/-- The complete carry table, ignoring whether a block starts a call. -/
private def row (port : Port) (ts : List Nat) (amount : Nat := 1) : List (Draw Port) :=
  ts.map fun t => ⟨port,t,amount⟩

def debt (phase : Bool) : List (Draw Port) :=
  row .load [0,1,2] 2 ++ row .address [0,1,2] 2 ++
  row .logic [1,2] 3 ++ row .logic [3,4,5,6,7] 2 ++ row .logic [8,9,10] ++
  row .integer [4,5,13] ++ row .branch [0,5,6,14] ++ row .packed [1,2,10] ++
  row .clear [1] ++ if phase then
    row .load [3] ++ row .address [3] ++ row .logic [0] ++
    row .branch [3] ++ row .clear [2,10]
  else
    row .logic [0] 2 ++ row .integer [12] ++ row .branch [2,13] ++
    row .packed [9] ++ row .clear [9]

inductive swap : Graph Bool Port where
  | block (phase first last : Bool) :
    swap phase (next phase last) (pitch phase last) (Pays.invoice (plan (tile phase first last)))

def seam : Board :=
  ⟨0,fun r => match r.val with
    | 0 => 13
    | 17 => 10
    | 18 => 9
    | 33 => 8
    | _ => 0⟩

def outlet (last : Bool) : Board := if last then empty 16 else seam

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem bank : Potential swap cap (tabulate debt) := by
  apply sparse
  · intro x
    cases x <;> decide +kernel
  intro x y n f arc
  cases arc with
  | block phase first last =>
    refine ⟨_,rfl,?_⟩
    decide +kernel +revert

theorem cell (phase first last : Bool) :
    let z := tile phase first last
    let n := pitch phase last
    path z = core (stem first last) ∧
    Scoreboard.check (List.finRange 34) seam (advance n n (outlet last)) z ∧
    Bounded .front 19 (n+19) z ∧ Dwell 19 z := by
  revert phase first last
  decide +kernel

end Accelerando.Utf8.Hot
