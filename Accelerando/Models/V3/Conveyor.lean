import Accelerando.Schedule.Debit

namespace Accelerando.V3.Conveyor
open Joint

inductive Port where
  | decode | readsIn | jumpsIn | simdIn
  | read | address | result | pair
  | integer | vector | predicate | branch
  | write | data
  deriving DecidableEq, Repr

def rate : Port → Nat
  | .decode => 10
  | .integer | .readsIn => 6
  | .simdIn => 5
  | .address | .result | .jumpsIn | .vector => 4
  | .read | .branch => 3
  | .pair | .write | .data => 2
  | .predicate => 1

def supply (u : Port) (_ : Nat) := rate u

inductive Form where
  | scalar | double | wide | integer | vector | predicate | jump | store | spill
  deriving DecidableEq, Repr

def route (ticks : Nat) (uses : List Port) : Route Port :=
  ⟨ticks,uses.map fun u => {unit := u}⟩

def front (f : Form) : Route Port :=
  route 1 <| match f with
    | .scalar | .double => [.decode,.readsIn]
    | .wide => [.decode,.readsIn,.simdIn]
    | .jump => [.decode,.jumpsIn]
    | .vector | .spill => [.decode,.simdIn]
    | _ => [.decode]

def issue : Form → Route Port
  | .scalar => route 4 [.read,.address,.result]
  | .double => route 4 [.read,.address,.result,.result,.pair]
  | .wide => route 6 [.read,.address,.result]
  | .integer => route 1 [.integer]
  | .vector => route 2 [.vector]
  | .predicate => route 2 [.predicate]
  | .jump => route 1 [.branch]
  | .store => route 1 [.write,.address,.data]
  | .spill => route 2 [.write,.address,.vector]

/-- Normalized trace. The rival chooses its own name space and path.
    No bound on operands, scratch names or address calculations. -/
structure Op (K : Type) where
  form : Form
  sources : List K := []
  targets : List K := []
  deriving DecidableEq, Repr

variable {K : Type}

def Op.expand (op : Op K) : Instruction K Port :=
  ⟨front op.form,issue op.form,op.sources,op.targets⟩

def Op.reads (op : Op K) :=
  match op.form with
  | .scalar | .double | .wide => 1
  | _ => 0

def clock (K : Type) [DecidableEq K] : Model (List (Op K)) Port :=
  ⟨supply,fun path => Scoreboard.jobs (path.map Op.expand)⟩

variable [DecidableEq K]

theorem service (tr : List (Op K)) {p : Plan Port} {w : Workload} {cap : Supply Port}
    (ok : Legal cap w ((clock K).lower tr) p) : demand Op.reads tr ≤ demand (meter .read) p := by
  refine Nat.le_trans ?_ (Scoreboard.debit (code := tr.map Op.expand) ok .read)
  have exactFee (op : Op K) : Scoreboard.fee .read op.expand = op.reads := by
    rcases op with ⟨f,_,_⟩
    cases f <;> rfl
  simp [demand,Function.comp_def,exactFee]

theorem drain (tr : List (Op K)) :
    ∀ j ∈ (clock K).lower tr, Trails .read 3 j := by
  apply Scoreboard.trail
  intro op mem
  obtain ⟨⟨f,s,t⟩,_,rfl⟩ := List.mem_map.mp mem
  simp only [Op.expand]
  cases f <;> decide +kernel

end Accelerando.V3.Conveyor
