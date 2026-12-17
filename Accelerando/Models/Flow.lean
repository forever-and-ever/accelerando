import Accelerando.Models.Resource
import Accelerando.Models.Span

namespace Accelerando.Flow

/-- FIFO retirement and out-of-order reuse have different blocking times.
    Each gate can be wired to a release or execution-start boundary. -/
inductive Gate where
  | ordered (uses : Op → Bool) (extra : Op → Nat) (history : Window)
  | pooled (uses : Op → Bool) (history : Pending)

def Gate.wait (op : Op) (t : Nat) : Gate → Nat
  | .ordered uses _ w => if uses op then max t w.limit else t
  | .pooled uses w => if uses op then max t w.limit else t

def Gate.record (op : Op) (span done : Nat) : Gate → Gate
  | .ordered uses extra w => .ordered uses extra <|
      if uses op then Nat.repeat (fun q => q.push span) (extra op) (w.push span) else w
  | .pooled uses w => .pooled uses <| if uses op then w.push done else w

structure Packing where
  width : Nat
  restrictedWidth : Nat
  restricted : Op → Bool
  first : Op → Bool := fun _ => false
  second : Op → Bool := fun _ => false

structure Packet where
  groups : Nat := 0
  free : Nat := 0
  restrictedFree : Nat := 0
  pairable : Bool := false

def Packing.issue (p : Packing) (r : Packet) (op : Op) : Packet :=
  if r.pairable && p.second op then {r with pairable := false}
  else
    let narrow := p.restricted op
    let fresh := r.free == 0 || (narrow && r.restrictedFree == 0)
    { groups := if fresh then r.groups + 1 else r.groups
      free := (if fresh then p.width else r.free) - 1
      restrictedFree := (if fresh then p.restrictedWidth else r.restrictedFree) - narrow.toNat
      pairable := p.first op }

structure Timing where
  load : Op → Nat
  forward : Op → Nat
  execute : Op → Nat
  lag : Op → Nat := fun _ => 0

structure Profile where
  packing : Packing
  timing : Timing
  releaseGates : List Gate := []
  startGates : List Gate := []
  resources : List (Resource Op) := []
  penalty : List Op → Nat := fun _ => 0

structure State where
  packet : Packet := {}
  release : Nat := 0
  span : Nat := 0
  ready : Ready := []
  releaseGates : List Gate
  startGates : List Gate

def State.admit (s : State) (op : Op) (group : Nat) :=
  s.releaseGates.foldl (Gate.wait op) (max s.release group)

def Timing.completion (t : Timing) (s : State) (op : Op) (release : Nat) :=
  let addr := max release (waitFor s.ready op.address)
  let loaded := if op.reads = 0 then addr else
    max (addr + t.load op) (waitFor s.ready op.writers (t.forward op))
  let start := s.startGates.foldl (Gate.wait op) (max loaded (waitFor s.ready op.data))
  start + t.execute op

def Profile.step (p : Profile) (s : State) (op : Op) : State :=
  let packet := p.packing.issue s.packet op
  let release := s.admit op (packet.groups - 1)
  let done := p.timing.completion s op release
  let span := max s.span done
  { packet, release, span
    ready := stamp s.ready op (done + p.timing.lag op)
    releaseGates := s.releaseGates.map (Gate.record op span done)
    startGates := s.startGates.map (Gate.record op span done) }

def Profile.measure (p : Profile) (trace : List Op) : State :=
  trace.foldl p.step {releaseGates := p.releaseGates, startGates := p.startGates}

structure Forecast where
  cycles : Nat
  span : Nat

def Profile.forecast (p : Profile) (trace : List Op) : Forecast :=
  let s := p.measure trace
  let pressure := Resource.bottleneck p.resources trace s.packet.groups
  ⟨max pressure s.span + p.penalty trace, s.span⟩

def Profile.price (p : Profile) (trace : List Op) := (p.forecast trace).cycles

/-- A resource law needs no assumptions about the rest of the pipeline. -/
theorem Profile.covers {p : Profile} {r : Resource Op} (mem : r ∈ p.resources)
    (trace : List Op) : r.cycles trace ≤ p.price trace :=
  Nat.le_trans (Resource.dominates mem trace _)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _))

end Accelerando.Flow
