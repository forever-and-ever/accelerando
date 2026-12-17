import Accelerando.Models.Trace

namespace Accelerando

/-- Completion times of the latest definitions. Unwritten sources are ready
    at entry; memory dependencies use the same clock as register dependencies. -/
abbrev Ready := List (Nat × Nat)

def waitFor (ready : Ready) (deps : List Nat) (latency : Nat := 0) : Nat :=
  deps.foldl (fun t key => max t ((ready.lookup key).getD 0 + latency)) 0

def stamp (ready : Ready) (op : Op) (done : Nat) : Ready :=
  op.destinations.foldl
    (fun r k => (k, done) :: r.eraseP (fun p => p.1 == k)) ready

/-- The last k prefix maxima, for a retirement gate k events back. -/
structure Window where
  free : Nat
  front : List Nat := []
  back : List Nat := []

def Window.limit (w : Window) : Nat :=
  if w.free = 0 then w.front.headD 0 else 0

def Window.push (w : Window) (t : Nat) : Window :=
  let front := if w.free = 0 then w.front.tail else w.front
  match front with
  | [] => ⟨w.free-1, (t :: w.back).reverse, []⟩
  | _ => ⟨w.free-1, front, t :: w.back⟩

/-- The k largest prior completion times, including ties. Unlike Window,
    this gate allows a later, shorter operation to free a slot first. -/
structure Pending where
  free : Nat
  times : List Nat := []

def Pending.limit (p : Pending) : Nat :=
  if p.free = 0 then p.times.headD 0 else 0

private def insertTime (t : Nat) : List Nat → List Nat
  | [] => [t]
  | a::as => if t ≤ a then t::a::as else a::insertTime t as

def Pending.push (p : Pending) (t : Nat) : Pending :=
  if p.free > 0 then ⟨p.free-1, insertTime t p.times⟩
  else if t ≤ p.limit then p
  else ⟨0, insertTime t p.times.tail⟩

end Accelerando
