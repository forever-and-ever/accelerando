import Accelerando.Schedule.Cut

namespace Accelerando.Joint

abbrev Train (R : Type) := List (Plan R)

variable {R : Type} [DecidableEq R] {cap : Supply R} {jobs : List (Job R)}
    {period : Nat} {train : Train R}

structure Repeats (cap : Supply R) (jobs : List (Job R)) (period : Nat) (train : Train R) :
    Prop where
  positive : 0 < period
  busy : 0 < train.length
  copies : ∀ p ∈ train, Legal cap .single jobs p
  pooled : Fits cap (footprint (.periodic period) train.flatten)

instance : Decidable (Repeats cap jobs period train) :=
  decidable_of_iff (0 < period ∧ 0 < train.length ∧ (∀ p ∈ train, Legal cap .single jobs p) ∧
    Fits cap (footprint (.periodic period) train.flatten))
    ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩, fun h =>
      ⟨h.positive,h.busy,h.copies,h.pooled⟩⟩

def meter (unit : R) (s : Slot R) :=
  demand (fun u => if u.unit = unit then u.amount else 0) s.route.uses

def total (unit : R) (ds : List (Draw R)) :=
  demand (fun u => if u.unit = unit then u.amount else 0) ds

theorem total_use (r : R) (w : Workload) (plan : Plan R) :
    total r (footprint w plan) = demand (meter r) plan := by
  induction plan with
  | nil => rfl
  | cons s ss ih =>
    have add (a b : List (Draw R)) : total r (a ++ b) = total r a + total r b := by
      simp [total,demand]
    have slot : total r (s.draws w) = meter r s := by
      simp [total,Slot.draws,meter,demand,Function.comp_def]
    change total r (s.draws w ++ footprint w ss) = _
    rw [add,ih,slot]
    rfl

theorem Fits.volume {ds : List (Draw R)} (ok : Fits cap ds) (r : R) (limit rate : Nat)
    (before : ∀ u ∈ ds, u.tick < limit)
    (supply : ∀ t, cap r t ≤ rate) : total r ds ≤ limit * rate := by
  induction limit generalizing ds with
  | zero =>
    cases ds with
    | nil => simp [total,demand]
    | cons u us => exact absurd (before u List.mem_cons_self) (Nat.not_lt_zero _)
  | succ n ih =>
    let prior := ds.filter (fun u => decide (u.tick < n))
    have partition : total r ds = total r prior + load ds r n := by
      unfold prior
      clear ok ih
      induction ds with
      | nil => rfl
      | cons u us rest =>
        rw [List.forall_mem_cons] at before
        have tail := rest before.2
        by_cases h : u.tick < n
        · have ne : u.tick ≠ n := by omega
          simp [total,load,demand,h,ne] at tail ⊢
          omega
        have eq : u.tick = n := by omega
        simp [total,load,demand,eq] at tail ⊢
        omega
    have fits : Fits cap prior := by
      intro u t
      apply Nat.le_trans _ (ok u t)
      unfold prior
      clear ok before ih partition
      induction ds with
      | nil => exact Nat.zero_le _
      | cons s ss rest =>
        simp only [load,demand,List.filter_cons,List.map_cons,List.sum_cons] at rest ⊢
        split <;> (try simp only [List.map_cons,List.sum_cons]) <;> omega
    rw [partition,Nat.succ_mul]
    exact Nat.add_le_add (ih fits fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
      (Nat.le_trans (ok _ _) (supply _))

omit [DecidableEq R] in
theorem per_copy {measure : Slot R → Nat} {count : Nat}
    (each : ∀ p ∈ train, count ≤ demand measure p) :
    train.length * count ≤ demand measure train.flatten := by
  induction train with
  | nil => simp
  | cons p ps ih =>
    rw [List.forall_mem_cons] at each
    have rest := ih each.2
    simp only [List.length_cons,Nat.succ_mul,demand,List.flatten_cons,List.map_append,
      List.sum_append] at *
    omega

theorem Repeats.capacity (h : Repeats cap jobs period train) (unit : R) (rate count : Nat)
    (supply : ∀ t, cap unit t ≤ rate)
    (each : ∀ p ∈ train, count ≤ demand (meter unit) p) :
    train.length * count ≤ period * rate := by
  have small : ∀ u ∈ footprint (.periodic period) train.flatten, u.tick < period := by
    intro u mem
    obtain ⟨s,_,draw⟩ := List.mem_flatMap.mp mem
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp draw
    exact Nat.mod_lt _ h.positive
  have volume := h.pooled.volume unit period rate small supply
  rw [total_use] at volume
  exact Nat.le_trans (per_copy each) volume

theorem finite_capacity (unit : R) (rate count : Nat)
    (supply : ∀ t, cap unit t ≤ rate)
    (each : ∀ p ∈ train, count ≤ demand (meter unit) p)
    (fits : Fits cap (footprint .single train.flatten))
    (done : Done train.flatten period)
    (inside : ∀ s ∈ train.flatten, ∀ u ∈ s.route.uses, u.tick < s.route.duration) :
    train.length * count ≤ period * rate := by
  have small : ∀ u ∈ footprint .single train.flatten, u.tick < period := by
    intro u mem
    obtain ⟨s,slot,draw⟩ := List.mem_flatMap.mp mem
    obtain ⟨d,use,rfl⟩ := List.mem_map.mp draw
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (inside s slot d use) s.start) (done s slot)
  have volume := fits.volume unit period rate small supply
  rw [total_use] at volume
  exact Nat.le_trans (per_copy each) volume

/-- Absolute reservations in n copies of a train. No pipeline reset. -/
def tile (period n : Nat) (base : List (Draw R)) :=
  base.flatMap fun u => (List.range n).map fun k => {u with tick := k * period + u.tick}

private theorem onePhase (p : Nat) (pos : 0 < p) (r : R) (t : Nat) (u : Draw R) (n : Nat) :
    load (tile p n [u]) r t ≤ load [{u with tick := u.tick % p}] r (t % p) := by
  have single (k : Nat) : load (tile p k [u]) r (k*p + u.tick) = 0 := by
    have absent : ∀ s ∈ tile p k [u], ¬(s.unit = r ∧ s.tick = k*p + u.tick) := by
      intro s mem
      simp only [tile,List.flatMap_cons,List.flatMap_nil,List.append_nil] at mem
      obtain ⟨i,h,rfl⟩ := List.mem_map.mp mem
      have := Nat.mul_lt_mul_of_pos_right (List.mem_range.mp h) pos
      exact fun hit => absurd (Nat.add_right_cancel hit.2) (Nat.ne_of_lt this)
    generalize tile p k [u] = ds at *
    induction ds with
    | nil => rfl
    | cons a ds ih =>
      rw [List.forall_mem_cons] at absent
      simp only [load,demand,List.map_cons,List.sum_cons,if_neg absent.1,Nat.zero_add]
      exact ih absent.2
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have step : tile p (n+1) [u] = tile p n [u] ++ [{u with tick := n*p + u.tick}] := by
      simp [tile,List.range_succ]
    rw [step]
    by_cases hit : n*p + u.tick = t
    · subst t
      have old := single n
      simp [load,demand,Nat.add_mod] at old ⊢
      omega
    simpa [load,demand,hit] using ih

theorem cycle_tiles {plan : Plan R} (positive : 0 < period)
    (pooled : Fits cap (footprint (.periodic period) plan))
    (flat : ∀ r t, cap r t = cap r 0) (n : Nat) :
    Fits cap (Joint.tile period n (footprint .single plan)) := by
  intro r t
  have periodized : footprint (.periodic period) plan =
      (footprint .single plan).map fun u => {u with tick := u.tick % period} := by
    simp [footprint,Slot.draws,List.map_flatMap,Function.comp_def,Workload.phase]
  have pay := pooled r (t % period)
  rw [periodized,flat] at pay
  rw [flat]
  refine Nat.le_trans ?_ pay
  suffices ∀ ds : List (Draw R), load (Joint.tile period n ds) r t ≤
      load (ds.map fun u => {u with tick := u.tick % period}) r (t % period) from this _
  intro ds
  induction ds with
  | nil => exact Nat.zero_le _
  | cons u ds ih =>
    have one := onePhase period positive r t u n
    simp only [Joint.tile,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      load,demand,List.map_cons,List.map_append,List.sum_append,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero] at one ih ⊢
    exact Nat.add_le_add one ih

theorem Repeats.tile (h : Repeats cap jobs period train)
    (flat : ∀ r t, cap r t = cap r 0) {d : Nat} (done : Done train.flatten d) (n : Nat) :
    Fits cap (Joint.tile period n (footprint .single train.flatten)) ∧
      ∀ i < n, ∀ s ∈ train.flatten, i * period + s.finish ≤ (n-1)*period + d := by
  constructor
  · exact cycle_tiles h.positive h.pooled flat n
  intro i lt s mem
  exact Nat.add_le_add (Nat.mul_le_mul_right period (by omega)) (done s mem)

end Accelerando.Joint
