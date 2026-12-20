import Accelerando.Schedule.Loom

namespace Accelerando.Joint

variable {R T : Type}

def Slot.delay (offset : Nat) (s : Slot R) := {s with start := offset + s.start}

/-- Relative placements keep response time meaningful even across a wrap. -/
structure Delivery (R : Type) where
  origin : Nat
  plan : Plan R

def Delivery.absolute (r : Delivery R) : Plan R := r.plan.map (Slot.delay r.origin)

def Delivery.trim (k : Nat) (r : Delivery R) : Delivery R := {r with plan := r.plan.drop k}

variable [DecidableEq R] {cap : Supply R} {jobs : List (Job R)} {period limit : Nat}
    {runs : List (Delivery R)}

structure Pace (cap : Supply R) (jobs : List (Job R)) (period limit : Nat)
    (runs : List (Delivery R)) : Prop where
  positive : 0 < period
  busy : 0 < runs.length
  response : ∀ r ∈ runs, Legal cap .single jobs r.plan ∧ Done r.plan limit
  pooled : Fits cap (footprint (.periodic period) (runs.flatMap Delivery.absolute))

theorem translated {plan : Plan R} (h : Legal cap .single jobs plan) (offset : Nat) :
    placed .single jobs (plan.map (Slot.delay offset)) := by
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by rw [List.length_map,h.length]),
    List.all_eq_true.mpr ?_⟩
  rintro ⟨j,s⟩ pair
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp pair
  simp only [List.zip,List.getElem?_zipWith,List.getElem?_map] at get
  cases a : jobs[i]? <;> cases b : plan[i]? <;> simp [a,b] at get
  rename_i job u
  obtain ⟨rfl,rfl⟩ := get
  obtain ⟨_,e,allowed,ready⟩ := h.slot b
  rw [a,Option.some.injEq] at e
  subst job
  obtain ⟨yes,valid⟩ := Bool.and_eq_true_iff.mp allowed
  obtain ⟨route,late,dur⟩ := of_decide_eq_true yes
  refine Bool.and_eq_true_iff.mpr ⟨?_,List.all_eq_true.mpr ?_⟩
  · exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨route,Nat.le_trans late
      (Nat.le_add_left _ _),dur⟩,valid⟩
  intro edge use
  have holds := ready edge use
  simp only [Edge.holds,List.getElem?_map] at holds ⊢
  cases found : plan[edge.source]? <;> simp [found] at holds ⊢
  cases k : edge.anchor <;> simp [Edge.accepts,k,Slot.delay,Slot.finish] at holds ⊢ <;> omega

omit [DecidableEq R] in
theorem footprint_sublist {xs ys : Plan R} (h : xs.Sublist ys) (w : Workload) :
    (footprint w xs).Sublist (footprint w ys) := by
  induction h with
  | slnil => exact .slnil
  | cons s _ ih =>
    exact List.Sublist.trans ih (List.sublist_append_right (s.draws w) _)
  | cons_cons s _ ih => exact List.Sublist.append (List.Sublist.refl _) ih

/-- Check placements separately, but capacity only once on the union.
    Unfolding that union and undoing a release supplies each local check. -/
theorem Pace.of_pool (pos : 0 < period) (nonempty : 0 < runs.length)
    (fixed : ∀ r t, cap r t = cap r 0)
    (individual : ∀ r ∈ runs, placed .single jobs r.plan ∧ Done r.plan limit)
    (pooled : Fits cap (footprint (.periodic period) (runs.flatMap Delivery.absolute))) :
    Pace cap jobs period limit runs := by
  refine ⟨pos,nonempty,?_,pooled⟩
  intro r mem
  refine ⟨⟨by decide,(individual r mem).1,?_⟩,(individual r mem).2⟩
  have sub : r.absolute.Sublist (runs.flatMap Delivery.absolute) := by
    rw [List.flatMap_def]
    exact List.sublist_flatten_of_mem (List.mem_map_of_mem mem)
  have localFit := (Fits.unfold pos fixed pooled).thin (footprint_sublist sub _)
  intro u t
  have eq : load (footprint .single r.absolute) u (r.origin+t) =
      load (footprint .single r.plan) u t := by
    simp only [Delivery.absolute,load,footprint,List.flatMap_map,Slot.draws,
      Slot.delay,Workload.phase]
    generalize r.plan = xs
    induction xs with
    | nil => rfl
    | cons s ss ih =>
      simp only [demand,List.flatMap_cons,List.map_append,List.sum_append,List.map_map,
        Function.comp_def,Nat.add_assoc,Nat.add_right_inj] at ih ⊢
      rw [ih]
  rw [← eq,fixed,← fixed u (r.origin+t)]
  exact localFit _ _

theorem Pace.repeats (h : Pace cap jobs period limit runs) (fixed : ∀ r t, cap r t = cap r 0) :
    Repeats cap jobs period (runs.map Delivery.absolute) := by
  have pooled : Fits cap (footprint (.periodic period) (runs.map Delivery.absolute).flatten) := by
    rw [← List.flatMap_def]
    exact h.pooled
  refine ⟨h.positive,by simpa using h.busy,?_,pooled⟩
  intro plan mem
  have subset : plan.Sublist (runs.map Delivery.absolute).flatten :=
    List.sublist_flatten_of_mem mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
  refine ⟨by decide,translated (h.response r hr).1 _,?_⟩
  exact (Fits.unfold h.positive fixed pooled).thin (footprint_sublist subset _)

theorem Pace.erase {m : Model T R} {f : Front T R} {t : T}
    (h : Pace m.supply ((m.prepend f).lower t) period limit runs) :
    Pace m.supply (m.lower t) period limit (runs.map (Delivery.trim (f.stages t).length)) := by
  refine ⟨h.positive,by simpa using h.busy,?_,?_⟩
  · intro r mem
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
    have resp := h.response q hq
    exact ⟨Front.erase resp.1,fun s hs => resp.2 _ (List.mem_of_mem_drop hs)⟩
  apply h.pooled.thin
  apply footprint_sublist
  clear h
  simp only [List.flatMap_map]
  induction runs with
  | nil => exact .slnil
  | cons a rest ih =>
    simp only [List.flatMap_cons,Delivery.absolute,Delivery.trim]
    exact List.Sublist.append ((List.drop_sublist _ _).map _) ih

/-- Optimize rate subject to a response deadline, with one schedule.
    Slower response times are allowed by weakening the deadline. -/
structure Timely {S : Type} (m : Model T R) (c : Contract S) (allow : Behavior S T → Prop)
    (program : Behavior S T) (goal : Point) : Prop where
  correct : Implements program c
  eligible : allow program
  attain : ∀ t, program.Run c t → ∃ runs,
    runs.length = goal.calls ∧ Pace m.supply (m.lower t) goal.ticks goal.latency runs
  exclude : ∀ q, allow q → Implements q c → ∃ t, q.Run c t ∧
    ∀ p rs, Pace m.supply (m.lower t) p goal.latency rs → goal.ticks * rs.length ≤ p * goal.calls

end Accelerando.Joint
