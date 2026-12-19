import Accelerando
open Accelerando

/-- The endpoint comes from a theorem about exactly this contract,
    competitor class, implementation and price. -/
def endpoint {S T : Type} (c : Contract S) (admit : Behavior S T → Prop)
    (exec : Behavior S T) (price : T → Nat) {cost : Nat}
    (_ : WorstOptimal c admit price exec cost) := cost

def counts {S T : Type} (c : Contract S) (exec : Behavior S T)
    (path : T) (_ : Uniform exec c path) (ops : T → List Op) : List Nat :=
  let events := ops path
  [events.length, demand Op.reads events, demand Op.writes events]

def report (stats : List Nat) : IO Unit :=
  IO.println <| String.intercalate " " <| stats.map toString

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
