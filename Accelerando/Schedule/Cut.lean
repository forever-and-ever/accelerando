import Accelerando.Schedule.Plan

namespace Accelerando.Joint

variable {R : Type} [DecidableEq R] {cap : Supply R} {w : Workload}
    {jobs : List (Job R)} {plan : Plan R}

theorem Legal.length (h : Legal cap w jobs plan) : plan.length = jobs.length :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h.covers).1

theorem Legal.slot (h : Legal cap w jobs plan) {i : Nat} {s : Slot R}
    (atSlot : plan[i]? = some s) :
    ∃ j, jobs[i]? = some j ∧ j.allows s ∧ ∀ e ∈ j.needs, e.holds w plan s.start := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp atSlot
  rw [h.length] at lt
  have job := List.getElem?_eq_getElem lt
  have mem : (jobs[i],s) ∈ jobs.zip plan := by
    apply List.mem_iff_getElem?.mpr
    exact ⟨i,by simp [List.zip,List.getElem?_zipWith,job,atSlot]⟩
  have pair := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h.covers).2 _ mem
  exact ⟨_,job,(Bool.and_eq_true_iff.mp pair).1,
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp pair).2⟩

structure Price (R : Type) where
  unit : R
  tick : Nat
  rate : Nat := 1
  deriving Repr

def cost (prices : List (Price R)) (supply : Supply R) :=
  demand (fun p => p.rate * supply p.unit p.tick) prices

def bill (w : Workload) (prices : List (Price R)) (slot : Slot R) :=
  cost prices (load (slot.draws w))

theorem Fits.dual {ds : List (Draw R)} (h : Fits cap ds) (prices : List (Price R)) :
    cost prices (load ds) ≤ cost prices cap := by
  induction prices with
  | nil => exact Nat.le_refl _
  | cons p ps ih => exact Nat.add_le_add (Nat.mul_le_mul_left _ (h _ _)) ih

theorem cost_append (prices : List (Price R)) (a b : List (Draw R)) :
    cost prices (load (a ++ b)) = cost prices (load a) + cost prices (load b) := by
  induction prices with
  | nil => rfl
  | cons p ps ih =>
    have plus : load (a ++ b) p.unit p.tick = load a p.unit p.tick + load b p.unit p.tick := by
      simp [load,demand]
    simp only [cost,demand,List.map_cons,List.sum_cons,plus,Nat.mul_add] at ih ⊢
    omega

theorem total_bill (w : Workload) (prices : List (Price R)) (plan : Plan R) :
    demand (bill w prices) plan = cost prices (load (footprint w plan)) := by
  induction plan with
  | nil =>
    induction prices with
    | nil => rfl
    | cons p ps ih =>
      simpa [cost,load,footprint,demand] using ih
  | cons s ss ih =>
    change bill w prices s + demand (bill w prices) ss =
      cost prices (load (s.draws w ++ footprint w ss))
    rw [ih,cost_append]; rfl

/-- Supply across a time cut. Rates need not be uniform over time or
    resources. This is independent of job count and operation vocabulary. -/
theorem Legal.cut (h : Legal cap w jobs plan) (prices : List (Price R)) :
    demand (bill w prices) plan ≤ cost prices cap := by
  rw [total_bill]
  exact h.resources.dual prices

theorem demand_le {A B : Type} {left : List A} {right : List B}
    {f : A → Nat} {g : B → Nat} (size : left.length = right.length)
    (point : ∀ (i : Nat) a b, left[i]? = some a → right[i]? = some b → f a ≤ g b) :
    demand f left ≤ demand g right := by
  induction left generalizing right with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    cases right with
    | nil => contradiction
    | cons y ys =>
      exact Nat.add_le_add (point 0 x y rfl rfl)
        (ih (Nat.succ.inj size) fun i a b => point (i+1) a b)

def collect {A : Type} (plan : Plan R) (f : Nat → Slot R → List A) :=
  plan.zipIdx.flatMap fun (s,i) => f i s

omit [DecidableEq R] in
theorem mem_collect {A : Type} {f : Nat → Slot R → List A} {x : A} {i : Nat} {s : Slot R}
    (atSlot : plan[i]? = some s) (mem : x ∈ f i s) : x ∈ collect plan f :=
  List.mem_flatMap.mpr ⟨(s,i),List.mem_zipIdx_iff_getElem?.mpr atSlot,mem⟩

theorem Legal.collect_le {A : Type} (h : Legal cap w jobs plan) (f : Nat → Slot R → List A)
    (prices : List (Price R))
    (paid : ∀ (i : Nat) s, plan[i]? = some s → (f i s).length ≤ bill w prices s) :
    (collect plan f).length ≤ cost prices cap := by
  have len : (collect plan f).length = demand (fun p => (f p.2 p.1).length) plan.zipIdx := by
    simp [collect,demand,List.flatMap_def,List.length_flatten,Function.comp_def]
  rw [len]
  refine Nat.le_trans (demand_le (by simp) ?_) (h.cut prices)
  intro i p s get atSlot
  simp only [List.getElem?_zipIdx,atSlot,Option.map_some,Option.some.injEq,Nat.zero_add] at get
  subst p
  exact paid _ _ atSlot

end Accelerando.Joint
