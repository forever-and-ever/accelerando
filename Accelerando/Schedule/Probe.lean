import Accelerando.Schedule.Warp
import Accelerando.Schedule.Grant
import Accelerando.Schedule.Concurrency

namespace Accelerando.Joint

/-- An explicit request is not an observation. -/
inductive Probe (K : Type) where
  | quiet
  | request (key : K)
  | demand (keys : List K)
  deriving DecidableEq, Repr

/-- Attach an I/O action to the execution side of a renamed operation. -/
structure Station (K G R : Type) where
  op : Instruction G R
  probe : Probe K := .quiet
  deriving DecidableEq, Repr

namespace Station
open Scoreboard
variable {K G R : Type}

abbrev Tape (K G R : Type) := List (Station K G R)

def core (xs : Tape K G R) := xs.map op

def tasks [DecidableEq G] (xs : Tape K G R) := jobs (core xs)

def marks (xs : Tape K G R) := xs.flatMap fun x => [.quiet,x.probe]

def log (xs : Tape K G R) (p : Plan R) :=
  (marks xs).zip (p.map Slot.start)

def tile (xs : Tape K G R) (ts : List (Nat × Nat)) : Tile G R :=
  (core xs).zipWith (fun op t => ⟨op,t.1,t.2⟩) ts

end Station
end Accelerando.Joint
