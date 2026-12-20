import Accelerando.Schedule.Pace

namespace Accelerando.Joint

/-- Price one reservation class at one tick. The job may have other
    reservations; using fewer of them only weakens the exclusion. -/
structure Quote (R : Type) where
  unit : R
  price : Nat

namespace Quote
variable {R : Type} [DecidableEq R]

def stamp (q : Quote R) (tick : Nat) : Price R := ⟨q.unit,tick,q.price⟩

def fee (q : Quote R) (s : Slot R) : Nat :=
  q.price * demand (fun u => if u.unit = q.unit ∧ u.tick = 0 then u.amount else 0) s.route.uses

omit [DecidableEq R] in
theorem collect {p : Price R} {ps : List (Price R)}
    (mem : p ∈ ps) (supply : Supply R) :
    p.rate * supply p.unit p.tick ≤ cost ps supply := by
  induction ps with
  | nil => contradiction
  | cons a as ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact Nat.le_add_right _ _
    exact Nat.le_trans (ih rest) (Nat.le_add_left _ _)

theorem covered (q : Quote R) (w : Workload) (s : Slot R) (o : Nat)
    {prices : List (Price R)} (mem : q.stamp (w.phase (o+s.start)) ∈ prices) :
    q.fee s ≤ bill w prices (s.delay o) := by
  refine Nat.le_trans ?_ (collect mem _)
  apply Nat.mul_le_mul_left
  simp only [Slot.draws,Slot.delay,stamp,load,demand,List.map_map,Function.comp_def]
  apply demand_mono
  intro u _
  by_cases h : u.unit = q.unit ∧ u.tick = 0
  · simp [h.1,h.2]
  simp [h]

theorem limits (q : Quote R) (p : Plan R) :
    demand q.fee p ≤ q.price * demand (meter q.unit) p := by
  induction p with
  | nil => simp [demand]
  | cons s rest ih =>
    change q.fee s + demand q.fee rest ≤ q.price * (meter q.unit s + demand _ rest)
    rw [Nat.mul_add]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ ?_) ih
    apply demand_mono
    intro d _
    by_cases same : d.unit = q.unit
    · simp [same]; split <;> omega
    simp [same]

end Quote

/-- A bill with a finite high window, followed by a finite low one.
    In a train the high window of any copy can subsidize all others. -/
structure Window (R : Type) where
  high : Quote R
  low : Quote R
  span : Nat
  tail : Nat

namespace Window
variable {R : Type} [DecidableEq R] (w : Window R) {cap : Supply R}
    {base extra : Nat} {jobs : List (Job R)} {p : Plan R}

def fee (s : Slot R) :=
  if s.start < w.span then w.high.fee s
  else if s.start < w.span+w.tail then w.low.fee s else 0

structure Priced (w : Window R) (cap : Supply R) (base extra : Nat) : Prop where
  high : ∀ t, w.high.price * cap w.high.unit t ≤ base + extra
  low : ∀ t, w.low.price * cap w.low.unit t ≤ base

def quotes (limit : Nat) (active : List Nat) :=
  (List.range limit).map fun t => (if t ∈ active then w.high else w.low).stamp t

omit [DecidableEq R] in
theorem budget (h : w.Priced cap base extra) (limit : Nat) (active : List Nat) :
    cost (w.quotes limit active) cap ≤ limit * base + active.length * extra := by
  let f := fun t => if t ∈ active then extra else 0
  have coupons : demand f (List.range limit) ≤ active.length * extra := by
    have count : demand f (List.range limit) =
        ((List.range limit).filter fun t => decide (t ∈ active)).length * extra := by
      generalize List.range limit = xs
      induction xs with
      | nil => simp [demand]
      | cons t ts ih =>
        by_cases mem : t ∈ active <;>
          simp [demand,f,mem,Nat.add_mul] at ih ⊢ <;> omega
    rw [count]
    exact Nat.mul_le_mul_right _ (List.Nodup.length_le_of_subset (List.nodup_range.filter _)
      fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  refine Nat.le_trans (show _ ≤ limit * base + demand f (List.range limit) from ?_)
    (Nat.add_le_add_left coupons _)
  rw [show limit * base = (List.range limit).length * base by simp]
  unfold quotes
  generalize List.range limit = xs
  induction xs with
  | nil => simp [cost,demand]
  | cons t ts ih =>
    by_cases mem : t ∈ active
    · have := h.high t
      simp only [cost,demand,List.map_cons,List.sum_cons,f,if_pos mem,Quote.stamp,
        List.length_cons,Nat.succ_mul] at ih ⊢
      omega
    have := h.low t
    simp only [cost,demand,List.map_cons,List.sum_cons,f,if_neg mem,Quote.stamp,
      List.length_cons,Nat.succ_mul] at ih ⊢
    omega

theorem isolated (price : w.Priced cap base extra) (ok : Legal cap .single jobs p) :
    demand w.fee p ≤ (w.span+w.tail)*base + w.span*extra := by
  let ps := w.quotes (w.span+w.tail) (List.range w.span)
  have lim : cost ps cap ≤ (w.span+w.tail)*base + w.span*extra := by
    simpa [ps] using w.budget price (w.span+w.tail) (List.range w.span)
  refine Nat.le_trans ?_ (Nat.le_trans (ok.cut ps) lim)
  apply demand_mono
  intro s _
  have paid (lt : s.start < w.span+w.tail) :
      (if s.start < w.span then w.high else w.low).fee s ≤ bill .single ps s := by
    have pay := Quote.covered (if s.start < w.span then w.high else w.low) .single s 0
      (prices := ps) (by
        apply List.mem_map.mpr
        exact ⟨s.start,List.mem_range.mpr lt,by simp [Workload.phase]⟩)
    simpa [Slot.delay] using pay
  unfold fee
  split
  · rename_i h
    simpa [h] using paid (by omega)
  rename_i h
  split
  · rename_i lt
    simpa [h] using paid lt
  exact Nat.zero_le _

def coverage (span : Delivery R → Nat) (period : Nat) (runs : List (Delivery R)) :=
  runs.flatMap fun r => (List.range (span r)).map fun i => (r.origin+i)%period

omit [DecidableEq R] in
theorem labels (span : Delivery R → Nat) (period : Nat) (runs : List (Delivery R)) :
    (coverage span period runs).length = demand span runs := by
  induction runs with
  | nil => simp [coverage,demand]
  | cons r rs ih => simp [coverage,demand] at ih ⊢

/-- The price is fixed for the entire period, even though each copy
    has its own alignment, routes and release tick. -/
theorem shared {period limit volume : Nat} {runs : List (Delivery R)}
    (span : Delivery R → Nat) (price : w.Priced cap base extra) (ok : Pace cap jobs period limit runs)
    (rich : ∀ r ∈ runs, ∀ s ∈ r.plan, w.low.fee s ≤ w.high.fee s)
    (billable : ∀ r ∈ runs, volume ≤ demand ({w with span := span r} : Window R).fee r.plan) :
    runs.length * volume ≤ period * base + demand span runs * extra := by
  let active := coverage span period runs
  let ps := w.quotes period active
  let mode := Workload.periodic period
  have lim : cost ps cap ≤ period * base + demand span runs * extra := by
    simpa only [ps,active,labels] using w.budget price period active
  refine Nat.le_trans ?_ (Nat.le_trans (ok.pooled.dual ps) lim)
  rw [← total_bill]
  have len : (runs.map Delivery.absolute).length = runs.length := List.length_map _
  rw [List.flatMap_def,← len]
  apply per_copy
  intro abs mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
  refine Nat.le_trans (billable r hr) ?_
  simp only [Delivery.absolute,demand,List.map_map,Function.comp_def]
  apply demand_mono
  intro s hs
  let t := (r.origin+s.start)%period
  have pay := Quote.covered (if t ∈ active then w.high else w.low) mode s r.origin
    (prices := ps) (List.mem_map.mpr ⟨t,List.mem_range.mpr (Nat.mod_lt _ ok.positive),rfl⟩)
  refine Nat.le_trans ?_ pay
  simp only [fee]
  by_cases early : s.start < span r
  · have useful : t ∈ active := List.mem_flatMap.mpr
      ⟨r,hr,List.mem_map.mpr ⟨s.start,List.mem_range.mpr early,rfl⟩⟩
    simp [useful,early]
  rw [if_neg early]
  split
  · split
    · exact rich _ hr _ hs
    exact Nat.le_refl _
  exact Nat.zero_le _

theorem peak (rich : ∀ s ∈ p, w.low.fee s ≤ w.high.fee s) :
    demand w.fee p ≤ w.high.price * demand (meter w.high.unit) p := by
  refine Nat.le_trans (demand_mono ?_) (w.high.limits p)
  intro s mem
  unfold fee
  split
  · exact Nat.le_refl _
  split
  · exact rich _ mem
  exact Nat.zero_le _

end Window
end Accelerando.Joint
