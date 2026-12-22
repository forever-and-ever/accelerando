import Accelerando.Schedule.Loom

namespace Accelerando.Joint

/-- A producer link before names are resolved to indices. -/
structure Link (I : Type) where
  fromJob : I
  anchor : Anchor := .finish
  lag : Nat := 0
  deriving DecidableEq, Repr

/-- A two-stage machine. Dispatch is ordered; execution is constrained
    by producer links and the shared reservation table. -/
structure Frame (I R : Type) where
  order : List I
  front : I → Route R
  routes : I → List (Route R)
  links : I → List (Link I)

structure Mark (R : Type) where
  enter : Nat
  issue : Slot R
  deriving DecidableEq, Repr

namespace Frame
variable {I R : Type} (g : Frame I R) (m : I → Mark R)

def gate (i : I) (k : Nat) : Job R :=
  {routes := [g.front i],
   needs := if k = 0 then [] else [{source := k-1, anchor := .start}]}

def dispatch (i : I) : Slot R := ⟨(m i).enter,g.front i⟩

def plan : Plan R := g.order.map (g.dispatch m) ++ g.order.map fun i => (m i).issue

def Resides (window : Nat) :=
  ∀ i ∈ g.order, (m i).issue.finish ≤ (m i).enter + window

def Active (i : I) :=
  0 < (g.front i).duration ∧ (∀ u ∈ (g.front i).uses, u.tick < (g.front i).duration) ∧
  (m i).enter ≤ (m i).issue.start ∧ (m i).issue.route ∈ g.routes i ∧
  0 < (m i).issue.route.duration ∧
  ∀ u ∈ (m i).issue.route.uses, u.tick < (m i).issue.route.duration

def Ready (i : I) :=
  ∀ e ∈ g.links i, e.fromJob ∈ g.order ∧
    (match e.anchor with
      | .start => (m e.fromJob).issue.start
      | .finish => (m e.fromJob).issue.finish) + e.lag ≤ (m i).issue.start

structure Sound : Prop where
  ordered : g.order.Pairwise fun a b => (m a).enter ≤ (m b).enter
  active : ∀ i ∈ g.order, g.Active m i
  ready : ∀ i ∈ g.order, g.Ready m i

variable [DecidableEq I]

def resolve (e : Link I) : Edge :=
  {source := g.order.length + g.order.idxOf e.fromJob,anchor := e.anchor,lag := e.lag}

def execute (i : I) (k : Nat) : Job R :=
  {routes := g.routes i,
   needs := {source := k,anchor := .start} :: (g.links i).map g.resolve}

def jobs := g.order.zipIdx.map (fun (i,k) => g.gate i k) ++
  g.order.zipIdx.map fun (i,k) => g.execute i k

variable [DecidableEq R] {g m}

omit [DecidableEq R] in
theorem size (g : Frame I R) : g.jobs.length = g.order.length + g.order.length := by
  simp [jobs]

omit [DecidableEq I] [DecidableEq R] in
theorem door {i : I} {k : Nat} (mem : g.order[k]? = some i) :
    (g.plan m)[k]? = some (g.dispatch m i) := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp mem
  rw [plan,List.getElem?_append_left (by simpa)]
  simp [mem]

omit [DecidableEq I] [DecidableEq R] in
theorem seat {i : I} {k : Nat} (mem : g.order[k]? = some i) :
    (g.plan m)[g.order.length + k]? = some (m i).issue := by
  simp only [plan,List.getElem?_append_right (show (g.order.map (g.dispatch m)).length ≤
    g.order.length + k by simp),List.length_map,Nat.add_sub_cancel_left,List.getElem?_map,
    mem,Option.map_some]

omit [DecidableEq R] in
theorem second {i : I} {k : Nat} (mem : g.order[k]? = some i) :
    g.jobs[g.order.length + k]? = some (g.execute i k) := by
  unfold jobs
  rw [List.getElem?_append_right (by simp)]
  simp [List.getElem?_zipIdx,mem]

theorem Sound.placed (ok : g.Sound m) :
    Joint.placed .single g.jobs (g.plan m) := by
  have len : (g.plan m).length = g.jobs.length := by simp [plan,size]
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true len,List.all_eq_true.mpr ?_⟩
  rintro ⟨j,s⟩ mem
  obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp mem
  simp only [List.length_zip,len,Nat.min_self,size] at hk
  have atPair := List.getElem?_eq_getElem (show k < (g.jobs.zip (g.plan m)).length by
    simpa only [List.length_zip,len,Nat.min_self,size])
  rw [eq] at atPair
  rw [List.zip,List.getElem?_zipWith] at atPair
  by_cases first : k < g.order.length
  · let i := g.order[k]
    have key : g.order[k]? = some i := List.getElem?_eq_getElem _
    have front : g.jobs[k]? = some (g.gate i k) := by
      rw [jobs,List.getElem?_append_left (by simpa)]
      simp [List.getElem?_zipIdx,key]
    rw [front,door key] at atPair
    cases atPair
    have active := ok.active i (List.getElem_mem first)
    refine Bool.and_eq_true_iff.mpr ⟨?_,List.all_eq_true.mpr ?_⟩
    · simp [Job.allows,dispatch,gate,active.1]
      exact fun u hu => decide_eq_true (active.2.1 u hu)
    intro e he
    by_cases zero : k = 0
    · simp [gate,zero] at he
    simp [gate,zero] at he
    subst e
    have prior : k-1 < g.order.length := by omega
    have order := List.pairwise_iff_getElem.mp ok.ordered (k-1) k prior first (by omega)
    have prev := door (m := m) (List.getElem?_eq_getElem prior)
    simp [Edge.holds,prev,Edge.accepts,dispatch,i,order]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt first)
  have lt : n < g.order.length := by omega
  let i := g.order[n]
  have key : g.order[n]? = some i := List.getElem?_eq_getElem _
  rw [second key,seat key] at atPair
  cases atPair
  have active := (ok.active i (List.getElem_mem lt)).2.2
  refine Bool.and_eq_true_iff.mpr ⟨?_,List.all_eq_true.mpr ?_⟩
  · simp [Job.allows,execute,active.2.1,active.2.2.1]
    exact active.2.2.2
  intro e he
  rcases List.mem_cons.mp he with rfl | link
  · simp [Edge.holds,door key,Edge.accepts,dispatch,active.1]
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp link
  obtain ⟨present,when⟩ := ok.ready i (List.getElem_mem lt) l hl
  have idx := List.idxOf_lt_length_iff.mpr present
  have target := List.getElem?_eq_getElem idx
  rw [List.getElem_idxOf] at target
  simp [Edge.holds,resolve,seat target,Edge.accepts]
  exact when

theorem Sound.legal {cap : Supply R} (ok : g.Sound m)
    (paid : Fits cap (footprint .single (g.plan m))) :
    Legal cap .single g.jobs (g.plan m) :=
  ⟨by decide,ok.placed,paid⟩

/-- A local bound on each execution route extends to any schedule,
    irrespective of extra work in the dispatch stage. -/
theorem pays {cap : Supply R} {p : Plan R} (h : Legal cap .single g.jobs p)
    (charge : I → Nat) (r : R) (scale : Nat)
    (rate : ∀ i ∈ g.order, ∀ u ∈ g.routes i, charge i ≤ scale * meter r ⟨0,u⟩) :
    demand charge g.order ≤ scale * demand (meter r) p := by
  have tail : (p.drop g.order.length).length = g.order.length := by
    rw [List.length_drop,h.length,size,Nat.add_sub_cancel_left]
  let price := fun s => scale * meter r s
  have paid : demand charge g.order ≤ demand price (p.drop g.order.length) := by
    refine demand_le tail.symm ?_
    intro i x s key hs
    rw [List.getElem?_drop] at hs
    obtain ⟨j,get,allows,_⟩ := h.slot hs
    rw [second key] at get
    cases get
    exact rate x (List.mem_iff_getElem?.mpr ⟨i,key⟩) s.route
      (of_decide_eq_true (Bool.and_eq_true_iff.mp allows).1).1
  have both := demand_append price (p.take g.order.length) (p.drop g.order.length)
  rw [List.take_append_drop] at both
  suffices demand price p = scale * demand (meter r) p by omega
  clear both paid tail h
  induction p with
  | nil => simp [demand]
  | cons s ss ih =>
    simp only [demand,price,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
    rw [ih]

/-- Check order and data flow separately for each copy. Only the
    reservation proof has to see the whole train. -/
theorem train {cap : Supply R} {p : Nat} {ms : List (I → Mark R)}
    (positive : 0 < p) (fixed : ∀ r t, cap r t = cap r 0)
    (nonempty : 0 < ms.length) (sound : ∀ a ∈ ms, g.Sound a)
    (pooled : Fits cap (footprint (.periodic p) (ms.map g.plan).flatten)) :
    Repeats cap g.jobs p (ms.map g.plan) := by
  refine ⟨positive,by simpa,?_,pooled⟩
  intro q mem
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
  apply (sound _ ha).legal
  apply Fits.unfold positive fixed
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp ha
  intro x t
  refine Nat.le_trans ?_ (pooled x t)
  simp only [List.map_append,List.flatten_append,List.map_cons,List.flatten_cons,
    footprint,List.flatMap_append,load_append]
  omega

end Frame
end Accelerando.Joint
