import Accelerando.Results.Utf8.Link
import Accelerando.Core.Slope

namespace Accelerando.Utf8.Hot
open Joint Joint.Scoreboard Zen2 Zen2.Weir X86.Vex X86.SysV

private def Late (ops : List Op) :=
  ∀ op ∈ core ops, ∀ r ∈ [op.front,op.execute], ∀ u ∈ r.uses,
    u.unit = Port.load → u.tick+4 < r.duration

private instance (ops : List Op) : Decidable (Late ops) := by unfold Late; infer_instance

theorem balance (first : Bool) (m : Nat) :
    Late (phrase first m) ∧ demand (fee .load) (core (phrase first m)) = 16*(m+1)+1 := by
  have block (f l : Bool) : Late (stem f l) ∧
      demand (fee .load) (core (stem f l)) = 16+l.toNat := by
    revert f l
    decide +kernel
  induction m generalizing first with
  | zero => exact block first true
  | succ m ih =>
    obtain ⟨a,b⟩ := block first false
    obtain ⟨r,s⟩ := ih false
    constructor
    · unfold Late
      rw [phrase,append,List.forall_mem_append]
      exact ⟨a,r⟩
    rw [phrase,append,demand_append,b,s]
    simp only [Bool.toNat_false]
    omega

abbrev Implementation := Behavior Slice.Entry (List Event)

/-- A hot-path certificate fixes only the jobs on eligible inputs.
    Mixed data and short strings still require total correctness. -/
structure Route (p : Implementation) : Prop where
  correct : Implements p (Slice.function answer)
  charge : ∀ {e t tr n}, Legal e → Guard.Hot e n → Slice.base e%32 = 0 →
    p.returns e t tr → ∀ b, Station.tasks (tape b tr) = Scoreboard.jobs (core (phrase true n))

theorem original (proof : mismatch.Closed) : Route Guard.validator :=
  ⟨(Guard.machine proof).1,linked proof⟩

def Actual (p : Implementation) (e : Caller) (n : Nat) (tr : Nat → List Event) :=
  ∀ i, i < n → ∃ t, p.returns (e i) t (tr i)

def tasks (tr : Nat → List Event) (i : Nat) := Station.tasks (tape 0 (tr i))

structure Witness (p : Implementation) (e : Caller) (n d : Nat) : Prop where
  correct : Implements p (Slice.function answer)
  inhabited : ∃ tr, Actual p e n tr
  pays : ∃ tiles : Nat → Weir.Tile,
    Retires straight .front 19 d 5 ((List.range n).flatMap tiles) ∧
    ∀ tr, Actual p e n tr → Batch supply (tasks tr) (fun i => plan (tiles i)) (List.range n) d

variable {p : Implementation} {e : Caller} {w : Nat → Nat} {m n d : Nat}

theorem Eligible.bind (hot : Eligible e w) {tr} (route : Route p)
    (ran : Actual p e n tr) {i : Nat} (hi : i ∈ List.range n) :
    tasks tr i = offer w i := by
  obtain ⟨t,call⟩ := ran _ (List.mem_range.mp hi)
  exact route.charge (hot i).1 (hot i).2.1 (hot i).2.2 call _

theorem admit (route : Route p) (hot : Eligible e w) (n : Nat) :
    Witness p e n (opening w n+19) := by
  have ok := route.correct
  refine ⟨ok,?_,film w,(schedule w n).2,?_⟩
  · have each (i : Nat) : ∃ tr t, p.returns (e i) t tr := by
      obtain ⟨t,tr,run⟩ := (ok.total _ (hot i).1).2
      exact ⟨tr,t,run⟩
    exact ⟨fun i => (each i).choose,fun i _ => (each i).choose_spec⟩
  intro tr run
  have frame := (schedule w n).1
  exact ⟨fun i hi => by rw [hot.bind route run hi]; exact frame.localFit i hi,
    frame.pooled,frame.done⟩

theorem included (route : Route p) (hot : Eligible e w) (run : Witness p e n d) :
    Rival e n d := by
  obtain ⟨tr,actual⟩ := run.inhabited
  obtain ⟨tiles,_,pooled⟩ := run.pays
  apply (exactLoad hot n d).mpr
  refine (pooled tr actual).cut .load 2 4 (loads w) (fun _ => Nat.le_refl _) ?_ ?_
  · intro i hi
    rw [hot.bind route actual hi]
    exact Scoreboard.trail (balance true (w i)).1
  intro i hi legal
  rw [hot.bind route actual hi] at legal
  have reads := Scoreboard.debit legal .load
  rw [(balance true (w i)).2] at reads
  exact reads

/-- At most fifteen ticks beyond the last compulsory load, once
    per batch, for arbitrary positive multiples of 512 bytes. -/
theorem deadline (route : Route p) (hot : Eligible e w) (n : Nat) (pos : 0 < n) :
    ∃ t, Witness p e n t ∧ ∀ d, Rival e n d → t ≤ d+15 := by
  refine ⟨_,admit route hot n,?_⟩
  intro d rival
  have lower := (exactLoad hot n d).mp rival
  have used : 0 < work w n := by
    cases n with
    | zero => contradiction
    | succ => rw [roll,loads]; omega
  unfold opening
  omega

theorem uniform (m n : Nat) : work (fun _ => m) n = n*(16*(m+1)+1) := by
  unfold work loads
  simp [demand,List.map_const',List.sum_replicate_nat]

/-- Exact sustained time per call, including link consumption. -/
theorem optimum (route : Route p) (hot : Eligible e (fun _ => m)) :
    Slope (Witness p e) (Rival e) (16*(m+1)+1) 2 38 0 := by
  refine ⟨by decide,?_,included route hot,?_⟩
  · intro n
    refine ⟨_,admit route hot n,?_⟩
    rw [opening,uniform]; omega
  intro n d rival
  rw [exactLoad hot,uniform] at rival
  omega

theorem one (route : Route p) (hot : Eligible e (fun _ => m)) (big : 16 ≤ m) :
    ∃ t, Witness p e 1 t ∧ ∀ d, Rival e 1 d → 10*t ≤ 11*d := by
  refine ⟨_,admit route hot 1,?_⟩
  intro d rival
  rw [exactLoad hot,uniform,Nat.one_mul] at rival
  rw [opening,uniform,Nat.one_mul]
  omega

end Accelerando.Utf8.Hot
