import Accelerando.Schedule.Cut

namespace Accelerando.Joint

abbrev Domains (R : Type) := Nat → List (Slot R)

variable {R : Type} [DecidableEq R] {cap : Supply R}
    {jobs : List (Job R)} {plan : Plan R} {dom : Domains R} {d : Nat}

def boxes (jobs : List (Job R)) (d : Nat) : Domains R := fun i =>
  match jobs[i]? with
  | none => []
  | some j => (List.range d).flatMap fun t =>
    (j.routes.map (Slot.mk t)).filter fun s => j.allows s && decide (s.finish ≤ d)

def Covered (dom : Domains R) (plan : Plan R) :=
  ∀ (i : Nat) s, plan[i]? = some s → s ∈ dom i

theorem Legal.covered (h : Legal cap .single jobs plan) (done : Done plan d) :
    Covered (boxes jobs d) plan := by
  intro i s atSlot
  obtain ⟨j,get,ok,_⟩ := h.slot atSlot
  have endBy := done s (List.mem_iff_getElem?.mpr ⟨i,atSlot⟩)
  have allowed := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  simp only [boxes,get]
  have early : s.start < d := by unfold Slot.finish at endBy; omega
  exact List.mem_flatMap.mpr ⟨s.start,List.mem_range.mpr early,List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨_,allowed.1,rfl⟩,Bool.and_eq_true_iff.mpr ⟨ok,decide_eq_true endBy⟩⟩⟩

def shave (jobs : List (Job R)) (dom : Domains R) : Domains R := fun i =>
  match jobs[i]? with
  | none => []
  | some j => (dom i).filter fun s =>
    j.needs.all fun e => (dom e.source).any (e.accepts .single s.start)

theorem Covered.shave (c : Covered dom plan) (h : Legal cap .single jobs plan) :
    Covered (shave jobs dom) plan := by
  intro i s atSlot
  obtain ⟨j,get,_,edges⟩ := h.slot atSlot
  simp only [Joint.shave,get]
  refine List.mem_filter.mpr ⟨c i s atSlot,List.all_eq_true.mpr ?_⟩
  intro e mem
  have ok := edges e mem
  unfold Edge.holds at ok
  cases found : plan[e.source]? with
  | none => simp [found] at ok
  | some parent =>
    rw [found] at ok
    exact List.any_eq_true.mpr ⟨parent,c _ _ found,ok⟩

/-- Tighten producer windows from a consumer's deadline. Every named
    consumer must have support, even when other successors have slack. -/
def pull (jobs : List (Job R)) (dom : Domains R) (consumer : Nat) : Domains R := fun i =>
  match jobs[consumer]? with
  | none => dom i
  | some j => (dom i).filter fun s => j.needs.all fun e =>
    e.source != i || (dom consumer).any fun t => e.accepts .single t.start s

theorem Covered.pull (c : Covered dom plan) (h : Legal cap .single jobs plan)
    (consumer : Nat) : Covered (pull jobs dom consumer) plan := by
  intro i s atSlot
  unfold Joint.pull
  cases get : jobs[consumer]? with
  | none => exact c _ _ atSlot
  | some j =>
    have lt := (List.getElem?_eq_some_iff.mp get).choose
    rw [← h.length] at lt
    have found := List.getElem?_eq_getElem lt
    obtain ⟨src,lookup,_,ready⟩ := h.slot found
    have eq := Option.some.inj (get.symm.trans lookup)
    subst src
    refine List.mem_filter.mpr ⟨c _ _ atSlot,List.all_eq_true.mpr ?_⟩
    intro e mem
    by_cases uses : e.source = i
    · apply Bool.or_eq_true_iff.mpr
      exact .inr (List.any_eq_true.mpr ⟨_,c _ _ found,by
        simpa only [Edge.holds,uses,atSlot,Option.any_some] using ready e mem⟩)
    simp [uses]

def splitAt (dom : Domains R) (i k : Nat) (left : Bool) : Domains R :=
  fun j => if i = j then if left then (dom j).take k else (dom j).drop k else dom j

omit [DecidableEq R] in
theorem Covered.partition (c : Covered dom plan) (i k : Nat) :
    Covered (splitAt dom i k true) plan ∨ Covered (splitAt dom i k false) plan := by
  suffices ∃ left, Covered (splitAt dom i k left) plan by
    obtain ⟨b,h⟩ := this
    cases b <;> simp [h]
  suffices ∃ left : Bool, ∀ s, plan[i]? = some s →
      s ∈ if left then (dom i).take k else (dom i).drop k by
    obtain ⟨b,h⟩ := this
    refine ⟨b,fun j s eq => ?_⟩
    unfold splitAt
    split
    · subst j; exact h _ eq
    exact c _ _ eq
  cases found : plan[i]? with
  | none => exact ⟨true,by simp⟩
  | some s =>
    have mem := c i s found
    rw [← List.take_append_drop k (dom i),List.mem_append] at mem
    rcases mem with h | h
    · exact ⟨true,by simpa using h⟩
    exact ⟨false,by simpa using h⟩

def overdrawn (cap : Supply R) (n : Nat) (dom : Domains R)
    (prices : List (Price R)) (floors : List Nat) : Bool :=
  decide (floors.length = n ∧ cost prices cap < floors.sum) &&
    floors.zipIdx.all fun (f,i) => (dom i).all fun s => decide (f ≤ bill .single prices s)

theorem Covered.affordable (c : Covered dom plan) (h : Legal cap .single jobs plan)
    {prices : List (Price R)} {floors : List Nat}
    (bad : overdrawn cap jobs.length dom prices floors) : False := by
  obtain ⟨header,every⟩ := Bool.and_eq_true_iff.mp bad
  obtain ⟨size,gt⟩ := of_decide_eq_true header
  have paid : demand id floors ≤ demand (bill .single prices) plan := by
    apply demand_le (size.trans h.length.symm)
    intro i f s get found
    have row := List.all_eq_true.mp every (f,i) (List.mem_zipIdx_iff_getElem?.mpr get)
    exact of_decide_eq_true (List.all_eq_true.mp row s (c i s found))
  simp only [demand, List.map_id] at paid
  exact Nat.not_le_of_gt gt (Nat.le_trans paid (h.cut prices))

/-- Search supplies choices, never a trusted "unsat". -/
inductive Refutation (R : Type) where
  | cut (prices : List (Price R)) (floors : List Nat)
  | split (job k : Nat) (left right : Refutation R)
  | propagate (next : Refutation R)
  | pull (consumer : Nat) (next : Refutation R)
  deriving Repr

def Refutation.verify (cap : Supply R) (jobs : List (Job R)) (dom : Domains R) :
    Refutation R → Bool
  | .cut prices floors => overdrawn cap jobs.length dom prices floors
  | .split i k a b => a.verify cap jobs (splitAt dom i k true) &&
    b.verify cap jobs (splitAt dom i k false)
  | .propagate a => a.verify cap jobs (shave jobs dom)
  | .pull i a => a.verify cap jobs (Joint.pull jobs dom i)

theorem Refutation.sound {a : Refutation R} (accept : a.verify cap jobs dom)
    (h : Legal cap .single jobs plan) (c : Covered dom plan) : False := by
  induction a generalizing dom with
  | cut => exact c.affordable h accept
  | split i k _ _ left right =>
    have both := Bool.and_eq_true_iff.mp accept
    exact (c.partition i k).elim (left both.1) (right both.2)
  | propagate _ ih => exact ih accept (c.shave h)
  | pull i _ ih => exact ih accept (c.pull h i)

theorem Refutation.excludes {a : Refutation R}
    (accept : a.verify cap jobs (boxes jobs d))
    (h : Legal cap .single jobs plan) : ¬Done plan d :=
  fun done => a.sound accept h (h.covered done)

end Accelerando.Joint
