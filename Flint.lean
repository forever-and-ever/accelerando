import Std

namespace Flint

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
  deriving Repr

structure Clock where
  issued : Nat := 0
  bytes : Nat := 0
  loads : Nat := 0
  stores : Nat := 0
  indexed : Nat := 0
  alu : Nat := 0
  vec : Nat := 0
  branches : Nat := 0
  span : Nat := 0
  ready : List (Nat × Nat) := []
  retirement : List Nat := []

def Clock.waitFor (c : Clock) (deps : List Nat) : Nat :=
  deps.foldl (fun t key => max t ((c.ready.lookup key).getD 0)) 0

def step (c : Clock) (op : Op) : Clock :=
  let release := max (c.issued / 6) (c.retirement[191]?.getD 0)
  let address := max release (c.waitFor op.address)
  let loaded := if op.reads = 0 then address else address + 5
  let done := max loaded (c.waitFor op.data) +
    (if op.pipe = .move ∧ op.reads > 0 ∧ op.writes = 0 then 0 else 1)
  let span := max c.span done
  { issued := c.issued + 1
    bytes := c.bytes + op.bytes
    loads := c.loads + op.reads
    stores := c.stores + op.writes
    indexed := c.indexed + if op.indexed then op.writes else 0
    alu := c.alu + if op.pipe = .integer then 1 else 0
    vec := c.vec + if op.pipe = .vector then 1 else 0
    branches := c.branches + if op.pipe = .branch then 1 else 0
    span
    ready := op.destinations.foldl
      (fun r k => (k, done) :: r.eraseP (fun p => p.1 == k)) c.ready
    retirement := span :: c.retirement }

def measure (ops : List Op) := ops.foldl step {}

def Clock.cycles (c : Clock) : Nat :=
  max ((c.loads + c.indexed + 1) / 2)
    ([c.stores, (c.loads + c.stores + 2) / 3, (c.issued + 5) / 6, (c.bytes + 31) / 32,
     (c.alu + 3) / 4, (c.vec + 3) / 4, c.branches].foldl max c.span)

theorem bandwidth (c : Clock) : c.loads * 32 ≤ 64 * c.cycles := by
  unfold Clock.cycles
  omega

end Flint
