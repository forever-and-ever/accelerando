import Accelerando.Results.Bitset.Exclusion
import Accelerando.Results.Bitset.Image
import Accelerando.Schedule.Export

namespace Accelerando.Bitset
open Joint V3

inductive Witness where
  | scalar | split | mixed | relaxed | neon | stock
  deriving DecidableEq, Repr

namespace Witness

def kernel : Witness → Kernel
  | .scalar | .relaxed => .scalar
  | .split => .split
  | .mixed => .mixed
  | .neon => .neon
  | .stock => .stock

def profile : Witness → Issue
  | .relaxed => .openPipe
  | .split => .pairs
  | .scalar | .mixed | .neon | .stock => .ports

def point : Witness → Point
  | .scalar => Bitset.scalar
  | .split => Bitset.split
  | .mixed => Bitset.mixed
  | .relaxed => free
  | .neon | .stock => ⟨11,3,2⟩

def jobs (w : Witness) := (V3.clock w.profile).lower w.kernel.trace

/-- Each mark is (start, index in the job's route list). -/
def issue : Kernel → Assignment
  | .scalar => [(0,0),(0,0),(1,0),(1,0),(4,0),(4,0),(5,0),(5,0),(5,0),(6,0),(1,0)]
  | .split => [(0,0),(0,0),(1,0),(1,0),(1,0),(4,0),(4,0),(5,0),(5,0),(5,0),(6,0),(1,0)]
  | .mixed => [(0,0),(0,0),(1,0),(1,0),(6,2),(5,0),(5,0),(8,0),(6,0),(0,0)]
  | .stock => [(0,0),(1,0),(0,0),(1,0),(7,2),(6,2),(8,0),(9,0),(0,0)]
  | .neon => [(0,0),(0,0),(1,0),(1,0),(6,2),(7,2),(8,0),(9,0),(0,0)]

def steady : Witness → List Assignment
  | .scalar => [
      [(1,0),(0,0),(0,0),(1,0),(5,0),(5,0),(5,0),(5,0),(6,0),(6,0),(6,0)]]
  | .split => [
      [(0,0),(0,0),(2,0),(0,0),(1,0),(4,0),(4,0),(6,0),(6,0),(5,0),(7,0),(1,0)],
      [(1,0),(1,0),(2,0),(2,0),(3,0),(5,0),(5,0),(7,0),(8,0),(6,0),(9,0),(10,0)],
      [(3,0),(3,0),(4,0),(5,0),(4,0),(7,0),(7,0),(9,0),(8,0),(8,0),(10,0),(10,0)],
      [(5,0),(5,0),(6,0),(6,0),(6,0),(9,0),(10,0),(10,0),(10,0),(11,0),(11,0),(7,0)]]
  | .mixed => [
      [(0,0),(0,0),(2,0),(0,0),(6,3),(6,0),(6,0),(8,1),(8,0),(4,0)],
      [(1,0),(1,0),(1,0),(2,0),(7,2),(6,0),(6,0),(9,1),(7,0),(5,0)]]
  | .relaxed => [
      [(0,0),(2,0),(0,0),(0,0),(6,0),(6,0),(4,0),(4,0),(7,0),(5,0),(7,0)],
      [(2,0),(2,0),(1,0),(1,0),(6,0),(6,0),(5,0),(5,0),(7,0),(6,0),(7,0)]]
  | .neon => [
      [(2,0),(0,0),(0,0),(0,0),(8,1),(6,3),(10,0),(8,0),(6,0)],
      [(1,0),(1,0),(2,0),(2,0),(7,2),(8,3),(9,1),(10,1),(9,0)]]

  | .stock => [
      [(2,0),(0,0),(0,0),(0,0),(6,3),(8,1),(10,0),(8,0),(6,0)],
      [(1,0),(2,0),(1,0),(2,0),(8,3),(7,2),(9,1),(10,1),(9,0)]]

def solo (w : Witness) : Assignment :=
  let marks := issue w.kernel
  ((List.range marks.length).map fun i => (i / 10,0)) ++ marks

def train (w : Witness) : List Assignment :=
  w.steady.zipIdx.map fun (marks,k) =>
    let n := marks.length
    let enqueue := (List.range n).map fun i =>
      ((k*n+i)*w.point.ticks / (n*w.point.calls),0)
    enqueue ++ marks

def single (w : Witness) := assign w.jobs w.solo
def stream (w : Witness) := batch w.jobs w.train

def SingleOK (w : Witness) :=
  Legal (V3.clock w.profile).supply .single w.jobs w.single ∧ Done w.single w.point.latency

def StreamOK (w : Witness) :=
  w.stream.length = w.point.calls ∧
    Repeats (V3.clock w.profile).supply w.jobs w.point.ticks w.stream

instance {w : Witness} : Decidable w.SingleOK := by unfold SingleOK; infer_instance
instance {w : Witness} : Decidable w.StreamOK := by unfold StreamOK; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem single_ok (w : Witness) : w.SingleOK := by
  cases w <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem stream_ok (w : Witness) : w.StreamOK := by
  cases w <;> decide +kernel

def dispatches (w : Witness) :=
  w.stream.flatMap fun p => (p.take w.kernel.trace.length).map Slot.start

-- Each period can dispatch all its calls in order before the next one.
-- The independent-train exclusion does not assume this restriction.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ordered (w : Witness) :
    w.dispatches.Pairwise (· ≤ ·) ∧ ∀ t ∈ w.dispatches, t < w.point.ticks := by
  cases w <;> decide +kernel

theorem achieved (w : Witness) :
    (V3.clock w.profile).attains w.kernel.trace w.point :=
  ⟨⟨w.single,w.single_ok.1,trivial,w.single_ok.2⟩,w.stream,w.stream_ok⟩

def program (w : Witness) := Kernel.routine w.kernel.bytes

theorem reaches (w : Witness) :
    Reaches (V3.clock w.profile) contract admits w.program w.point := by
  refine ⟨w.kernel.correct.toImplements,w.kernel.admitted,?_⟩
  rintro tr ⟨_,_,pre,ran⟩
  rw [w.kernel.correct.only pre ran]
  exact w.achieved

end Witness
end Accelerando.Bitset
