import Accelerando.Bounds.Read
import Accelerando.Core.Refinement

namespace Accelerando.Adaptive

variable {Input Key Value Answer Event State : Type} {width : Nat}

/-- The next action may depend on every answer so far. Duplicate a key
    when a transfer needs fewer than `width` distinct observations. -/
inductive Action (State Key Value Answer Event : Type) (width : Nat) where
  | stop (answer : Answer)
  | ask (beats : List (Fin width → Key)) (event : Event) (next : List Value → State)

def probes (beats : List (Fin width → Key)) := beats.flatMap List.ofFn

inductive Exec (observe : Input → Key → Value) (reads : Event → Nat)
    (step : State → Action State Key Value Answer Event width) (x : Input) :
    State → List Key → List Event → Answer → Prop where
  | stop {s out} : step s = .stop out → Exec observe reads step x s [] [] out
  | ask {s beats e f rest events out} : step s = .ask beats e f → reads e = beats.length →
      Exec observe reads step x (f ((probes beats).map (observe x))) rest events out →
      Exec observe reads step x s (probes beats ++ rest) (e::events) out

variable {observe : Input → Key → Value} {reads : Event → Nat}
    {step : State → Action State Key Value Answer Event width} {s : State}
    {x y : Input} {ids ids' : List Key} {ops ops' : List Event} {out out' : Answer}

def Solves (observe : Input → Key → Value) (answer : Input → Answer) (reads : Event → Nat)
    (step : State → Action State Key Value Answer Event width) (s : State) :=
  ∀ x, ∃ ids ops, Exec observe reads step x s ids ops (answer x)

theorem replay (a : Exec observe reads step x s ids ops out)
    (b : Exec observe reads step y s ids' ops' out')
    (same : ∀ i ∈ ids, observe x i = observe y i) : out = out' := by
  induction a generalizing ids' ops' out' with
  | stop h =>
    cases b with
    | stop g => rw [g] at h; exact (Action.stop.inj h).symm
    | ask g _ _ => rw [g] at h; contradiction
  | @ask s beats e f rest tail out h _ _ ih =>
    cases b with
    | stop g => rw [g] at h; contradiction
    | ask g _ more =>
      rw [h] at g
      obtain ⟨rfl, rfl, rfl⟩ := Action.ask.inj g
      have eq : (probes beats).map (observe x) = (probes beats).map (observe y) :=
        List.map_congr_left fun i hi => same i (List.mem_append_left _ hi)
      apply ih
      · rw [eq]; exact more
      · exact fun i hi => same i (List.mem_append_right _ hi)

private theorem probeCount (beats : List (Fin width → Key)) :
    (probes beats).length = width * beats.length := by
  induction beats with
  | nil => simp [probes]
  | cons b bs ih =>
    unfold probes at *
    simp [ih, Nat.mul_add, Nat.add_comm]

theorem Exec.observations (a : Exec observe reads step x s ids ops out) :
    ids.length = width * demand reads ops := by
  induction a with
  | stop => simp [demand]
  | @ask _ beats e _ _ _ _ _ charge _ ih =>
    rw [List.length_append, probeCount, ih]
    simp [demand, charge, Nat.mul_add]

theorem Exec.accounted {answer : Input → Answer} (ok : Solves observe answer reads step s)
    (a : Exec observe reads step x s ids ops out) :
    Accounted observe answer width reads ops := by
  refine ⟨x, ids, ?_, Nat.le_of_eq a.observations⟩
  intro y same
  obtain ⟨_, _, first⟩ := ok x
  obtain ⟨_, _, second⟩ := ok y
  exact (replay a first (by simp)).symm.trans (replay a second same)

def Runs (observe : Input → Key → Value) (reads : Event → Nat)
    (step : State → Action State Key Value Answer Event width) (s : State) (tr : List Event) :=
  ∃ x ids out, Exec observe reads step x s ids tr out

theorem refines {answer : Input → Answer} :
    Refines (Solves observe answer reads step) (Runs observe reads step)
      (Accounted observe answer width reads) := by
  rintro _ ok _ ⟨_, _, _, ran⟩
  exact ran.accounted ok

end Accelerando.Adaptive
