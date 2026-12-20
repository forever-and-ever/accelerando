import Accelerando.Schedule.Slack

namespace Accelerando.Joint

variable {R : Type} [DecidableEq R] {cap : Supply R} {jobs : List (Job R)} {plan : Plan R}

def Trails (unit : R) (ticks : Nat) (j : Job R) :=
  ∀ r ∈ j.routes, ∀ u ∈ r.uses, u.unit = unit → u.tick + ticks < r.duration

private theorem selected (r : R) (ds : List (Draw R)) :
    total r (ds.filter (·.unit == r)) = total r ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    by_cases h : d.unit = r <;> simp [total,demand,h] at ih ⊢ <;> exact ih

def Clearance (unit : R) (lag : Nat) (plan : Plan R) :=
  ∀ s ∈ plan, ∀ u ∈ s.route.uses, u.unit = unit → u.tick + lag < s.route.duration

theorem Legal.clearance (h : Legal cap .single jobs plan) {unit : R} {lag : Nat}
    (trail : ∀ j ∈ jobs, Trails unit lag j) : Clearance unit lag plan := by
  intro s atS v used hit
  obtain ⟨k,atK⟩ := List.mem_iff_getElem?.mp atS
  obtain ⟨j,key,allow,_⟩ := h.slot atK
  have route := (of_decide_eq_true (Bool.and_eq_true_iff.mp allow).1).1
  exact trail j (List.mem_iff_getElem?.mpr ⟨k,key⟩) _ route v used hit

/-- A reservation that must precede completion by an extra k ticks
    cannot use the last k columns of a finite calendar. -/
theorem Clearance.volume {unit : R} {lag : Nat} (h : Clearance unit lag plan)
    {rate d : Nat} (supply : ∀ i, cap unit i ≤ rate)
    (fits : Fits cap (footprint .single plan)) (done : Done plan d) :
    demand (meter unit) plan ≤ (d-lag)*rate := by
  rw [← total_use unit .single,← selected]
  apply (fits.thin List.filter_sublist).volume _ _ _ _ supply
  intro u mem
  obtain ⟨raw,hit⟩ := List.mem_filter.mp mem
  obtain ⟨s,atS,use⟩ := List.mem_flatMap.mp raw
  obtain ⟨v,used,rfl⟩ := List.mem_map.mp use
  have before := h s atS v used (eq_of_beq hit)
  have ends := done _ atS
  change s.start + s.route.duration ≤ d at ends
  change s.start + v.tick < d-lag
  omega

theorem Legal.by_deadline (unit : R) (rate lag : Nat)
    (supply : ∀ i, cap unit i ≤ rate) (trail : ∀ j ∈ jobs, Trails unit lag j)
    {d : Nat} (h : Legal cap .single jobs plan) (done : Done plan d) :
    demand (meter unit) plan ≤ (d-lag)*rate :=
  (h.clearance trail).volume supply h.resources done

end Accelerando.Joint
