import Accelerando.Schedule.Wiring
import Accelerando.Results.Utf8.Dual.Admission

namespace Accelerando.Utf8.Dual
open Joint Zen2.Weir X86.SysV

structure Tuning (s : Sluice) (p : Pool) : Prop where
  rate : s.Rate p
  safe : s.transit ≤ p.latency
  scale : p.Scale 8
  reach : p.channels ≤ 40

variable {s : Sluice} {p : Pool} {b r w : Nat → Nat} {q n d : Nat}

theorem wiring (big : 512 ≤ q) : Wiring q (slot q) := by
  constructor
  · intro k
    by_cases h : k < q
    · exact iff_of_true (rank big h).1 h
    rw [outside big (by omega)]
  intro j k hj hk eq
  exact (rank big hj).2.symm.trans ((congrArg (key q) eq).trans (rank big hk).2)

def Executes (f : Behavior Slice.Entry (List X86.Vex.Event)) (b w : Nat → Nat) (x : Fresh.Stream) (n : Nat) (tr : Fresh.Traces) :=
  ∀ i, i < n → ∃ e t, Fresh.Layout (b i) (w i) e ∧ e.data = x i ∧ f.returns e t (tr i)

abbrev Realized := Executes validator

theorem Executes.actual {tr : Fresh.Traces} {x : Fresh.Stream} (run : Executes validator b w x n tr) :
    Actual b w n tr := by
  intro i hi
  obtain ⟨e,t,here,_,ok⟩ := run i hi
  exact ⟨e,t,here,ok⟩

theorem Large.inhabited {f : Behavior Slice.Entry (List X86.Vex.Event)} (size : Large b w n)
    (ok : Implements f (Slice.function answer)) (x : Fresh.Stream) :
    ∃ tr, Executes f b w x n tr := by
  have each (i : Nat) : ∃ tr, i < n → ∃ e t,
      Fresh.Layout (b i) (w i) e ∧ e.data = x i ∧ f.returns e t tr := by
    by_cases hi : i < n
    · obtain ⟨e,here⟩ := (size i hi).2
      let a := {e with data := x i}
      obtain ⟨t,tr,ran⟩ := (ok.total a here.1).2
      exact ⟨tr,fun _ => ⟨a,t,here,rfl,ran⟩⟩
    exact ⟨[],fun lt => (hi lt).elim⟩
  exact ⟨fun i => (each i).choose,fun i => (each i).choose_spec⟩

def Tuning.controller (c : Tuning s p) := route c.scale c.reach

/-- One policy for every release history. Its decisions refer to physical
    addresses, not to the permutation used to construct the schedule. -/
structure Scheduled (s : Sluice) (driver : Marshal p Port) (clock : Nat → Cadence)
    (r b w : Nat → Nat) (n d : Nat) : Prop where
  correct : Implements validator (Slice.function answer)
  inhabited : ∀ x, ∃ tr, Realized b w x n tr
  acts : ∃ plan fills, Directs driver r w n plan fills ∧
    Quarters .front (fun i => sheet (w i))
      clock plan n d 150 5 ∧
    ∀ tr, Actual b w n tr → s.Coupled supply r w (Fresh.lower b tr) n d plan
      (fun k => (fills k).start)

abbrev Online (c : Tuning s p) (r b w : Nat → Nat) :=
  Scheduled s (c.controller.marshal sheet slot)
    (fun i => c.controller.time r w i (sheet (w i))) r b w

def Challenge (s : Sluice) (r b w : Nat → Nat) (x : Fresh.Stream) :=
  s.Rival r (Fresh.line b) (Fresh.result b w) x

def Rivals (s : Sluice) (r b w : Nat → Nat) (n d : Nat) :=
  ∀ x, Challenge s r b w x n d

theorem Scheduled.included {driver : Marshal p Port} {clock : Nat → Cadence}
    (run : Scheduled s driver clock r b w n d) :
    Rivals s r b w n d := by
  intro x
  obtain ⟨tr,taken⟩ := run.inhabited x
  obtain ⟨plan,fills,_,_,ok⟩ := run.acts
  exact ⟨_,_,(ok tr taken.actual).ledger,Fresh.enough b w x n⟩

theorem policy (proof : mismatch.Closed) (c : Tuning s p)
    (size : Large b w n) (sorted : ∀ i j, i ≤ j → r i ≤ r j) :
    Online c r b w n (c.controller.deadline r w n) := by
  have ok := (machine proof).1
  obtain ⟨tr,taken⟩ := size.inhabited ok (fun _ _ => 0)
  let v := c.controller
  refine ⟨ok,size.inhabited ok,_,_,v.follows sheet r w n sorted slot,?_,?_⟩
  · refine v.quarters r w (score:=fun i => sheet (w i)) (age:=15)
      (admitTrace proof c.scale c.reach size taken.actual) ?_
      (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)
    exact fun i _ => retired (pairs (w i))
  intro tr run
  exact Sluice.couple v (slot:=slot) (fun i hi => wiring (size i hi).1) c.rate c.safe
    (v.assemble r w (score:=fun i => sheet (w i))
      (admitTrace proof c.scale c.reach size run) (fun _ _ => rfl))

end Accelerando.Utf8.Dual
