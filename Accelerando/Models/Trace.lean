import Std

namespace Accelerando

/- Model-facing facts about one executed operation. Read and write counts
    are transfers, not source-level memory operands. Writers carry the
    identifiers of the last stores to the bytes this operation reads. -/
inductive Pipe where
  | integer | vector | branch | move
  deriving DecidableEq, Repr

/-- Register identifiers include flags and any forwarded memory dependencies. -/
structure Op where
  bytes : Nat
  pipe : Pipe
  reads : Nat := 0
  writes : Nat := 0
  indexed : Bool := false
  address : List Nat := []
  data : List Nat := []
  destinations : List Nat := []
  writers : List Nat := []
  vectorOperand : Bool := false
  compare : Bool := false
  branchSite : Option Nat := none
  deriving Repr, DecidableEq

def Op.isVector (op : Op) := op.vectorOperand || op.pipe == .vector

end Accelerando
