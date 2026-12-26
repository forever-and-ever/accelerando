import Accelerando.Results.Bitset.Forecast

namespace Accelerando.Bitset.Loop
open Joint Palette V3 AArch64.Block

def tile (t : V3.Trace) : V3.Trace :=
  let body := t.dropLast
  let copies := (List.range 4).flatMap fun i =>
    body.map fun n => {n with refs := n.refs.map (· + i * body.length)}
  copies ++ [{form := .integer},{form := .choice,refs := [copies.length]}]

def four (k : Kernel) := tile k.trace

def cycles (p : Issue) (k : Kernel) :=
  let z := forecast p k
  4 * z.ticks / z.calls

def jobs (p : Issue) (k : Kernel) := (V3.clock p).lower (four k)

/-- Dispatch wraps from the last branch back to the first dispatch.
    The decrement consumes its own result from the preceding iteration. -/
def feedback (k : Kernel) : List (Nat × Edge) :=
  let n := (four k).length
  let counter := 2*n - 2
  [(0,{source := n-1,anchor := .start,back := 1}),
    (counter,{source := counter,back := 1})]

def wraps (k : Kernel) (period : Nat) (plan : Plan V3.Unit) : Bool :=
  (feedback k).all fun (i,e) =>
    plan[i]?.any fun s => e.holds (.periodic period) plan s.start

def Valid (p : Issue) (k : Kernel) (marks : Assignment) :=
  let plan := assign (jobs p k) marks
  Repeats (V3.clock p).supply (jobs p k) (cycles p k) [plan] ∧ wraps k (cycles p k) plan

instance {p : Issue} {k : Kernel} {marks : Assignment} : Decidable (Valid p k marks) := by
  unfold Valid
  infer_instance

/-- The two loop-control operations consume no address service. -/
private theorem count (k : Kernel) :
    (work loads (four k),work stores (four k),work pairs (four k)) =
      match k with
      | .scalar => (16,8,16)
      | .split => (20,8,12)
      | .mixed => (16,8,8)
      | .neon | .stock => (16,8,0) := by
  cases k <;> decide +kernel

theorem minimum {p : Issue} {k : Kernel} {batch : Train V3.Unit} {t : Nat}
    (h : Repeats (V3.clock p).supply (jobs p k) t batch) :
    batch.length * cycles p k ≤ t := by
  obtain ⟨other,len,ok⟩ := (erase p).train (four k) t batch h
  obtain ⟨_,address,pair,result⟩ := limits ok
  rw [len] at address pair result
  have eq := count k
  generalize work loads (four k) = l at address result eq
  generalize work stores (four k) = s at address eq
  generalize work pairs (four k) = x at pair result eq
  cases p <;> cases k <;>
    simp [rate,cycles,forecast,Witness.point,free,scalar,split,mixed] at address pair result eq ⊢ <;>
    obtain ⟨rfl,rfl,rfl⟩ := eq <;> omega

/-- The least permissive profile with this interval, for each graph. -/
def representative : Issue → Kernel → Issue
  | .openPipe, .scalar => .openPipe
  | .openPipe, .split | .pairs, .split => .pairs
  | _, _ => .ports

private def marks : Issue → Kernel → Assignment
  | .ports, .scalar => [
      (1,0),(0,0),(3,0),(0,0),(5,0),(5,0),(7,0),(9,0),(8,0),
      (10,0),(1,0),(2,0),(3,0),(2,0),(7,0),(8,0),(7,0),(7,0),
      (9,0),(8,0),(6,0),(6,0),(4,0),(4,0),(10,0),(11,0),(8,0),
      (8,0),(12,0),(11,0),(5,0),(5,0),(7,0),(7,0),(9,0),(9,0),
      (11,0),(11,0),(11,0),(12,0),(12,0),(13,0)]
  | .openPipe, .scalar => [
      (3,0),(3,0),(1,0),(0,0),(7,0),(7,0),(5,0),(5,0),(8,0),
      (7,0),(1,0),(1,0),(2,0),(2,0),(5,0),(5,0),(7,0),(7,0),
      (6,0),(11,0),(2,0),(5,0),(4,0),(3,0),(9,0),(9,0),(8,0),
      (8,0),(10,0),(9,0),(5,0),(4,0),(6,0),(6,0),(9,0),(9,0),
      (10,0),(10,0),(10,0),(11,0),(10,0),(11,0)]
  | .ports, .split => [
      (1,0),(2,0),(0,0),(3,0),(3,0),(7,0),(7,0),(7,0),(7,0),
      (8,0),(9,0),(1,0),(5,0),(3,0),(2,0),(2,0),(9,0),(9,0),
      (8,0),(8,0),(10,0),(9,0),(4,0),(4,0),(8,0),(6,0),(6,0),
      (9,0),(8,0),(12,0),(12,0),(11,0),(13,0),(6,0),(5,0),(7,0),
      (7,0),(7,0),(10,0),(10,0),(12,0),(12,0),(12,0),(13,0),(12,0),
      (13,0)]
  | .pairs, .split => [
      (0,0),(5,0),(1,0),(1,0),(0,0),(9,0),(9,0),(5,0),(5,0),
      (10,0),(6,0),(1,0),(2,0),(2,0),(2,0),(5,0),(6,0),(6,0),
      (10,0),(10,0),(7,0),(11,0),(4,0),(4,0),(3,0),(3,0),(3,0),
      (8,0),(8,0),(7,0),(7,0),(9,0),(8,0),(5,0),(7,0),(6,0),
      (6,0),(6,0),(11,0),(11,0),(10,0),(10,0),(12,0),(11,0),(11,0),
      (12,0)]
  | .ports, .mixed => [
      (2,0),(3,0),(2,0),(1,0),(10,0),(6,0),(6,0),(12,0),(10,0),
      (3,0),(2,0),(1,0),(3,0),(9,3),(7,0),(8,0),(11,0),(9,0),
      (5,0),(5,0),(5,0),(6,0),(11,3),(10,0),(11,0),(13,0),(12,0),
      (4,0),(4,0),(6,0),(4,0),(10,3),(11,0),(11,0),(13,1),(14,0),
      (13,0),(14,0)]
  | .ports, .neon => [
      (2,0),(0,0),(1,0),(0,0),(8,3),(7,2),(10,0),(9,0),(5,0),
      (1,0),(3,0),(2,0),(12,1),(9,1),(14,0),(11,1),(3,0),(4,0),
      (6,0),(3,0),(10,3),(12,3),(12,0),(14,1),(5,0),(5,0),(4,0),
      (4,0),(11,3),(10,1),(13,0),(13,1),(14,0),(15,0)]
  | .ports, .stock => [
      (0,0),(2,0),(0,0),(5,0),(11,3),(8,2),(10,1),(13,1),(1,0),
      (1,0),(2,0),(1,0),(7,2),(10,3),(12,1),(9,1),(2,0),(3,0),
      (3,0),(3,0),(9,3),(9,2),(11,1),(11,0),(4,0),(5,0),(4,0),
      (4,0),(12,3),(10,2),(12,0),(14,1),(14,0),(15,0)]
  | _, _ => []

def schedule (p : Issue) (k : Kernel) : Assignment :=
  let times := marks (representative p k) k
  ((List.range times.length).map fun i => (i * cycles p k / times.length, 0)) ++ times

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem witnesses :
    Valid .openPipe .scalar (schedule .openPipe .scalar) ∧
    Valid .ports .scalar (schedule .ports .scalar) ∧
    Valid .pairs .split (schedule .pairs .split) ∧
    Valid .ports .split (schedule .ports .split) ∧
    Valid .ports .mixed (schedule .ports .mixed) ∧
    Valid .ports .neon (schedule .ports .neon) ∧
    Valid .ports .stock (schedule .ports .stock) := by
  and_intros <;> decide +kernel

theorem checked (p : Issue) (k : Kernel) :
    Valid (representative p k) k (schedule p k) := by
  obtain ⟨opened,scalar,paired,split,mixed,neon,stock⟩ := witnesses
  cases k with
  | scalar => cases p; exact opened; exact scalar; exact scalar
  | split => cases p; exact paired; exact paired; exact split
  | mixed => cases p <;> exact mixed
  | neon => cases p <;> exact neon
  | stock => cases p <;> exact stock

theorem exactRate (p : Issue) (k : Kernel) :
    ∃ plan, Repeats (V3.clock p).supply (jobs p k) (cycles p k) [plan] ∧
      wraps k (cycles p k) plan := by
  have h := checked p k
  have same : cycles p k = cycles (representative p k) k := by cases p <;> cases k <;> rfl
  have cap : ∀ u, rate (representative p k) u ≤ rate p u := by
    intro u
    cases p <;> cases k <;> cases u <;> first | exact Nat.le_refl _ | decide
  let plan := assign (jobs (representative p k) k) (schedule p k)
  refine ⟨plan,?_⟩
  rw [same]
  have source : Repeats (V3.clock (representative p k)).supply
      (jobs (representative p k) k) (cycles (representative p k) k) [plan] := h.1
  refine ⟨⟨source.positive,source.busy,?_,?_⟩,h.2⟩
  · intro q mem
    have old := source.copies q mem
    exact ⟨old.valid,old.covers,fun r i => Nat.le_trans (old.resources r i) (cap r)⟩
  exact fun r i => Nat.le_trans (source.pooled r i) (cap r)

end Accelerando.Bitset.Loop
