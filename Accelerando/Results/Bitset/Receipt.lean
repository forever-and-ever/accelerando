import Accelerando.Results.Bitset.Measured

namespace Accelerando.Bitset
open Joint V3

def images (p : Issue) := (roster p).map fun w => (w.kernel.bytes,w.point)

theorem certified (p : Issue) :
    Linked (V3.clock p) contract admits Kernel.routine (images p) := by
  constructor
  · cases p <;> decide +kernel
  · cases p <;> exact optimal _

namespace Receipt
open Lean (Json toJson)

def kernels : List Kernel := [.scalar,.split,.mixed,.neon,.stock]
def profiles : List Issue := [.openPipe,.pairs,.ports]

private def label {α : Type} [Repr α] (a : α) := ((reprStr a).splitOn ".").getLast!

def selected : Issue → Kernel → Witness
  | .openPipe, .scalar => .relaxed
  | _, .scalar => .scalar
  | _, .split => .split
  | _, .mixed => .mixed
  | _, .neon => .neon
  | _, .stock => .stock

def train (p : Issue) (k : Kernel) :=
  if p = .ports ∧ k = .split then [Witness.split.solo] else (selected p k).train

def feasible (p : Issue) (k : Kernel) :=
  let g := (V3.clock p).lower k.trace
  let q := forecast p k
  let single := assign g (selected p k).solo
  let stream := batch g (train p k)
  Legal (V3.clock p).supply .single g single ∧ Done single q.latency ∧
    stream.length = q.calls ∧ Repeats (V3.clock p).supply g q.ticks stream

private theorem supply {p r : Issue} (inc : ∀ u, rate p u ≤ rate r u) {k : Kernel}
    (same : selected p k = selected r k)
    (point : forecast p k = forecast r k) (list : train p k = train r k)
    (h : feasible p k) : feasible r k := by
  unfold feasible at *
  rw [← same,← point,← list]
  obtain ⟨solo,done,len,more⟩ := h
  refine ⟨⟨solo.valid,solo.covers,fun u t => Nat.le_trans (solo.resources u t) (inc u)⟩,
    done,len,more.positive,more.busy,?_,fun u t => Nat.le_trans (more.pooled u t) (inc u)⟩
  intro b mem
  have held := more.copies b mem
  exact ⟨held.valid,held.covers,fun u t => Nat.le_trans (held.resources u t) (inc u)⟩

theorem checked (p : Issue) (k : Kernel) : feasible p k := by
  have base : ∀ w : Witness, feasible w.profile w.kernel := by
    intro w
    have one := w.single_ok
    have stream := w.stream_ok
    cases w <;> exact ⟨one.1,one.2,stream⟩
  have special : feasible .ports .split := by unfold feasible; decide +kernel
  have core : feasible (Loop.representative p k) k := by
    cases k with
    | scalar => cases p; exact base .relaxed; exact base .scalar; exact base .scalar
    | split => cases p; exact base .split; exact base .split; exact special
    | mixed => cases p <;> exact base .mixed
    | neon => cases p <;> exact base .neon
    | stock => cases p <;> exact base .stock
  exact supply (by intro u; cases k <;> cases p <;> cases u <;> first | exact Nat.le_refl _ | decide)
    (by cases k <;> cases p <;> rfl) (by cases k <;> cases p <;> rfl)
    (by cases k <;> cases p <;> rfl) core

private def benchmark (p : Issue) (k : Kernel) :=
  (Loop.jobs p k).zipIdx.map fun (job,i) =>
    let more : List Edge := (Loop.feedback k).filterMap fun (link : Nat × Edge) =>
      if i = link.1 then some link.2 else none
    {job with needs := job.needs ++ more}

private def sample (p : Issue) (k : Kernel) :=
  let g := (V3.clock p).lower k.trace
  let q := forecast p k
  let w := selected p k
  let dump := describe label (rate p)
  Json.mkObj [
    ("latency",toJson q.latency),("ticks",toJson q.ticks),("calls",toJson q.calls),
    ("graph",dump g),("solo",toJson w.solo),("train",toJson (train p k)),
    ("loop",Json.mkObj [
      ("graph",dump (benchmark p k)),
      ("ticks",toJson (Loop.cycles p k)),("plan",toJson (Loop.schedule p k))])]

private def profile (p : Issue) := Json.mkObj [
  ("frontier",toJson ((roster p).map fun w => label w.kernel)),
  ("forecasts",Json.mkObj (kernels.map fun k => (label k,sample p k)))]

def report := Json.mkObj [
  ("profiles",Json.mkObj (profiles.map fun p => (label p,profile p))),
  ("operations",Json.mkObj (kernels.map fun k =>
    (label k,toJson (k.trace.map fun n => label n.form))))]

end Receipt
end Accelerando.Bitset
