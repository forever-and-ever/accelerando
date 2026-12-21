import Accelerando.Core.Deadline
import Accelerando.Core.Capacity

namespace Accelerando.Joint

/-- A relative reservation in a route, or an absolute one after placement. -/
structure Draw (R : Type) where
  unit : R
  tick : Nat := 0
  amount : Nat := 1
  deriving DecidableEq, Repr

structure Route (R : Type) where
  duration : Nat
  uses : List (Draw R)
  deriving DecidableEq, Repr

structure Slot (R : Type) where
  start : Nat
  route : Route R
  deriving DecidableEq, Repr

inductive Anchor where
  | start
  | finish
  deriving DecidableEq, Repr

structure Edge where
  source : Nat
  anchor : Anchor := .finish
  lag : Nat := 0
  back : Nat := 0
  deriving DecidableEq, Repr

structure Job (R : Type) where
  routes : List (Route R)
  needs : List Edge := []
  release : Nat := 0
  deriving DecidableEq, Repr

inductive Workload where
  | single
  | periodic (period : Nat)
  deriving DecidableEq, Repr

abbrev Supply (R : Type) := R → Nat → Nat
abbrev Plan (R : Type) := List (Slot R)

variable {R T : Type}

def Workload.phase (w : Workload) (t : Nat) :=
  match w with
  | .single => t
  | .periodic p => t % p

def Slot.finish (s : Slot R) := s.start + s.route.duration

def Slot.draws (s : Slot R) (w : Workload) : List (Draw R) :=
  s.route.uses.map fun u => {u with tick := w.phase (s.start + u.tick)}

def footprint (w : Workload) (plan : Plan R) := plan.flatMap (·.draws w)

def Edge.accepts (e : Edge) (w : Workload) (start : Nat) (s : Slot R) : Bool :=
  let t := match e.anchor with
    | .start => s.start
    | .finish => s.finish
  match w with
  | .single => decide (e.back = 0 ∧ t + e.lag ≤ start)
  | .periodic p => decide (t + e.lag ≤ start + p * e.back)

def Edge.holds (e : Edge) (w : Workload) (plan : Plan R) (start : Nat) : Bool :=
  plan[e.source]?.any (e.accepts w start)

variable [DecidableEq R]

def Job.allows (j : Job R) (s : Slot R) : Bool :=
  decide (s.route ∈ j.routes ∧ j.release ≤ s.start ∧ 0 < s.route.duration) &&
    s.route.uses.all fun u => decide (u.tick < s.route.duration)

def placed (w : Workload) (jobs : List (Job R)) (plan : Plan R) : Bool :=
  decide (plan.length = jobs.length) &&
    (jobs.zip plan).all fun (j,s) => j.allows s && j.needs.all (·.holds w plan s.start)

def load (ds : List (Draw R)) (r : R) (t : Nat) :=
  demand (fun u => if u.unit = r ∧ u.tick = t then u.amount else 0) ds

def Fits (cap : Supply R) (ds : List (Draw R)) := ∀ r t, load ds r t ≤ cap r t

def check (cap : Supply R) (ds : List (Draw R)) : Bool :=
  ds.all fun u => decide (load ds u.unit u.tick ≤ cap u.unit u.tick)

theorem load_zero {ds : List (Draw R)} {r : R} {t : Nat}
    (absent : ∀ u ∈ ds, ¬(u.unit = r ∧ u.tick = t)) : load ds r t = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.forall_mem_cons] at absent
    simp only [load,demand,List.map_cons,List.sum_cons,if_neg absent.1]
    exact (Nat.zero_add _).trans (ih absent.2)

theorem check_iff {cap : Supply R} {ds : List (Draw R)} :
    check cap ds = true ↔ Fits cap ds := by
  simp only [check, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h r t
    by_cases found : ∃ u ∈ ds, u.unit = r ∧ u.tick = t
    · obtain ⟨u,mem,rfl,rfl⟩ := found
      exact h u mem
    rw [load_zero (fun u mem eq => found ⟨u,mem,eq⟩)]
    exact Nat.zero_le _
  exact fun fits u _ => fits _ _

private theorem filter_load (ds : List (Draw R)) (p : R → Bool) (r : R) (t : Nat) :
    load (ds.filter fun u => p u.unit) r t = if p r then load ds r t else 0 := by
  induction ds with
  | nil => simp [load,demand]
  | cons u us ih =>
    by_cases same : u.unit = r
    · cases h : p r <;> simp [load,demand,same,h] at ih ⊢ <;> simp [ih]
    cases h : p u.unit <;> simp [load,demand,h,same] at ih ⊢ <;> exact ih

/-- Kernel reduction is expensive on a long, shared reservation list.
    Partition by resource, keeping the direct definition as the oracle. -/
def grouped (cap : Supply R) : Nat → List (Draw R) → Bool
  | 0, ds => check cap ds
  | _ + 1, [] => true
  | n + 1, u::rest =>
    let ds := u::rest
    check cap (ds.filter fun d => d.unit == u.unit) &&
      grouped cap n (ds.filter fun d => d.unit != u.unit)

theorem grouped_iff (cap : Supply R) (n : Nat) (ds : List (Draw R)) :
    grouped cap n ds = true ↔ Fits cap ds := by
  induction n generalizing ds with
  | zero => exact check_iff
  | succ n ih =>
    cases ds with
    | nil => simp [grouped,Fits,load,demand]
    | cons u rest =>
      rw [grouped,Bool.and_eq_true_iff,check_iff,ih]
      let here := fun r => r == u.unit
      let away := fun r => r != u.unit
      have a := filter_load (u::rest) here
      have b := filter_load (u::rest) away
      constructor
      · rintro ⟨l,r⟩ unit tick
        have left := l unit tick
        have right := r unit tick
        rw [a] at left
        rw [b] at right
        by_cases h : unit = u.unit
        · simpa [here,h] using left
        simpa [away,h] using right
      intro fits
      constructor
      · intro unit tick
        rw [a]
        split
        · exact fits _ _
        exact Nat.zero_le _
      intro unit tick
      rw [b]
      split
      · exact fits _ _
      exact Nat.zero_le _

instance {cap : Supply R} {ds : List (Draw R)} : Decidable (Fits cap ds) :=
  decidable_of_iff (grouped cap ds.length ds) (grouped_iff ..)

/-- A single placement controls edge times and every reservation. -/
structure Legal (cap : Supply R) (w : Workload) (jobs : List (Job R)) (plan : Plan R) : Prop where
  valid : w ≠ .periodic 0
  covers : placed w jobs plan
  resources : Fits cap (footprint w plan)

instance {cap : Supply R} {w : Workload} {jobs : List (Job R)} {plan : Plan R} :
    Decidable (Legal cap w jobs plan) :=
  decidable_of_iff (w ≠ .periodic 0 ∧ placed w jobs plan ∧ Fits cap (footprint w plan))
    ⟨fun ⟨h,a,b⟩ => ⟨h,a,b⟩, fun h => ⟨h.valid,h.covers,h.resources⟩⟩

def Done (plan : Plan R) (time : Nat) := ∀ s ∈ plan, s.finish ≤ time

instance {plan : Plan R} {time : Nat} : Decidable (Done plan time) :=
  inferInstanceAs (Decidable (∀ s ∈ plan, s.finish ≤ time))

structure Model (T R : Type) where
  supply : Supply R
  lower : T → List (Job R)

def Model.clock (m : Model T R) (permit : T → Plan R → Prop := fun _ _ => True) :
    Clock T where
  meets t d := ∃ plan, Legal m.supply .single (m.lower t) plan ∧ permit t plan ∧ Done plan d
  later := by
    rintro t a b ⟨plan,ok,extra,finish⟩ le
    exact ⟨plan,ok,extra,fun s h => Nat.le_trans (finish s h) le⟩

/-- Period is not a makespan bound. A slot may start many periods after release. -/
def Model.initiation (m : Model T R) : Clock T where
  meets t d := ∃ p plan, p ≤ d ∧ Legal m.supply (.periodic p) (m.lower t) plan
  later := by
    rintro t a b ⟨p,plan,period,legal⟩ le
    exact ⟨p,plan,Nat.le_trans period le,legal⟩

theorem Model.restrict (m : Model T R) (permit : T → Plan R → Prop) :
    (m.clock permit).Refines m.clock := by
  rintro t d ⟨p,ok,_,done⟩
  exact ⟨p,ok,trivial,done⟩

end Accelerando.Joint
