import Accelerando.Models.Pressure
import Accelerando.Models.Span

namespace Accelerando.Zen2.HotV2

structure Rename where
  groups : Nat := 0
  room : Nat := 0
  vectors : Nat := 0
  compare : Bool := false

def Rename.issue (r : Rename) (op : Op) : Rename :=
  if r.compare && op.pipe == .branch then {r with compare := false}
  else
    let fresh := r.room == 0 || (op.isVector && r.vectors == 0)
    { groups := if fresh then r.groups + 1 else r.groups
      room := (if fresh then 5 else r.room) - 1
      vectors := (if fresh then 4 else r.vectors) - op.isVector.toNat
      compare := op.compare }

structure Clock where
  loads : Nat := 0
  stores : Nat := 0
  indexed : Nat := 0
  scalar : Nat := 0
  alu : Nat := 0
  rename : Rename := {}
  release : Nat := 0
  span : Nat := 0
  ready : Ready := []
  retirement : Window := {free := 224}
  loadQueue : Window := {free := 44}
  storeQueue : Window := {free := 48}
  scheduler : Pending := {free := 20}
  waiting : Pending := {free := 100}
  branches : List (Nat × Nat) := []
  exits : Nat := 0

def executes (op : Op) := op.isVector && (op.pipe != .move || op.writes > 0)

def releaseAt (c : Clock) (op : Op) (group : Nat) :=
  let release := max c.release (max group c.retirement.limit)
  let release := if op.reads > 0 then max release c.loadQueue.limit else release
  let release := if op.writes > 0 then max release c.storeQueue.limit else release
  if executes op then max release c.waiting.limit else release

def completion (c : Clock) (op : Op) (release : Nat) :=
  let pointer := max release (waitFor c.ready op.address)
  let loaded := if op.reads = 0 then pointer else
    max (pointer + 5) (waitFor c.ready op.writers (if op.isVector then 8 else 6))
  let start := max loaded (waitFor c.ready op.data)
  let start := if executes op then max start c.scheduler.limit else start
  let merge := op.reads > 0 && !op.isVector && op.data.any op.destinations.contains
  if op.pipe == .move && op.writes == 0 && !merge then start else start + 1

def step (c : Clock) (op : Op) : Clock :=
  let rename := c.rename.issue op
  let release := releaseAt c op (rename.groups - 1)
  let done := completion c op release
  let span := max c.span done
  let (branches, exits) := match op.branchSite with
    | none => (c.branches, c.exits)
    | some site =>
      let n := (c.branches.lookup site).getD 0
      ((site, n+1) :: c.branches.eraseP (fun p => p.1 == site), if n = 64 then c.exits+1 else c.exits)
  { loads := c.loads + op.reads
    stores := c.stores + op.writes
    indexed := c.indexed + if op.indexed then op.writes else 0
    scalar := c.scalar + if !op.indexed && !op.isVector then op.writes else 0
    alu := c.alu + if op.pipe = .integer then 1 else 0
    rename, release, span, branches, exits
    ready := stamp c.ready op done
    retirement := c.retirement.push span
    loadQueue := if op.reads > 0 then c.loadQueue.push span else c.loadQueue
    storeQueue := if op.writes > 0 then c.storeQueue.push span else c.storeQueue
    scheduler := if executes op then c.scheduler.push done else c.scheduler
    waiting := if executes op then c.waiting.push done else c.waiting }

def measure (ops : List Op) := ops.foldl step {}

def Clock.pressure (c : Clock) :=
  max (Accelerando.pressure (2 * (c.loads + c.indexed) + c.scalar) 4)
    (max c.stores (max (Accelerando.pressure (10 * c.alu) 33) c.rename.groups))

def Clock.cycles (c : Clock) := max c.pressure c.span + 21 * c.exits

def price (trace : List Op) := (measure trace).cycles

theorem pressureBound (c : Clock) : c.pressure ≤ c.cycles :=
  Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _)

theorem readLaw : Capacity Op.reads price 2 := by
  apply pressureLaw step {} Clock.loads Clock.cycles Op.reads 2 (fun _ _ => rfl)
  intro c
  have h := supplied (units := 2 * (c.loads + c.indexed) + c.scalar) (by decide : 0 < 4)
  have paid : pressure (2 * (c.loads + c.indexed) + c.scalar) 4 ≤ c.cycles :=
    Nat.le_trans (Nat.le_max_left _ _) (pressureBound c)
  omega

theorem writeLaw : Capacity Op.writes price 1 := by
  apply pressureLaw step {} Clock.stores Clock.cycles Op.writes 1 (fun _ _ => rfl)
  intro c
  rw [Nat.one_mul]
  exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (pressureBound c))

end Accelerando.Zen2.HotV2
