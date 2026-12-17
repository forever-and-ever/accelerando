import Accelerando.Models.Pressure
import Accelerando.Models.Span

namespace Accelerando.Zen2.HotV1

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
  ready : Ready := []
  retirement : Window := {free := 192}

def completion (c : Clock) (op : Op) : Nat :=
  let release := max (c.issued / 6) c.retirement.limit
  let address := max release (waitFor c.ready (op.address ++ op.writers))
  let loaded := if op.reads = 0 then address else address + 5
  let done := max loaded (waitFor c.ready op.data) +
    (if op.pipe = .move ∧ op.reads > 0 ∧ op.writes = 0 then 0 else 1)
  done

def step (c : Clock) (op : Op) : Clock :=
  let done := completion c op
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
    ready := stamp c.ready op done
    retirement := c.retirement.push span }

def measure (ops : List Op) := ops.foldl step {}

def Clock.pressure (c : Clock) : Nat :=
  max ((c.loads + c.indexed + 1) / 2)
    (max c.stores ([(c.loads + c.stores + 2) / 3, (c.issued + 5) / 6, (c.bytes + 31) / 32,
     (c.alu + 3) / 4, (c.vec + 3) / 4, c.branches].foldl max 0))

def Clock.cycles (c : Clock) := max c.pressure c.span

def price (trace : List Op) := (measure trace).cycles

theorem readLaw : Capacity Op.reads price 2 := by
  apply pressureLaw step {} Clock.loads Clock.cycles Op.reads 2 (fun _ _ => rfl)
  intro c
  have h : (c.loads + c.indexed + 1) / 2 ≤ c.cycles :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  omega

theorem writeLaw : Capacity Op.writes price 1 := by
  apply pressureLaw step {} Clock.stores Clock.cycles Op.writes 1 (fun _ _ => rfl)
  intro c
  rw [Nat.one_mul]
  exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))

end Accelerando.Zen2.HotV1
