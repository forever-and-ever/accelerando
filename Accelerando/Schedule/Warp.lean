import Accelerando.Schedule.Cadence

namespace Accelerando.Joint.Cadence
variable {R X : Type} (c : Cadence) {p : Plan R} {s : Slot R} {d t : Nat}

def warp (s : Slot R) := {s with start := c.atTick s.start}

def Immediate (p : Plan R) := ∀ s ∈ p, ∀ draw ∈ s.route.uses, draw.tick = 0

theorem activeRelease (h : Service.From (c.count t) p) : Service.From t (p.map c.warp) := by
  intro s hs
  obtain ⟨q,mem,rfl⟩ := List.mem_map.mp hs
  exact c.released.mp (h _ mem)

theorem finishes (ok : Done p d) (live : ∀ y ∈ p, 0 < y.route.duration) :
    Done (p.map c.warp) (c.endAt d) := by
  intro s hs
  obtain ⟨q,mem,rfl⟩ := List.mem_map.mp hs
  have high := ok q mem
  have := live q mem
  unfold Slot.finish at high
  cases d with
  | zero => omega
  | succ d =>
    have range := c.distance (show q.start ≤ d by omega)
    change c.atTick q.start + q.route.duration ≤ c.atTick d + 1
    omega

theorem edge {e : Edge} (old : e.holds .single p s.start) :
    e.holds .single (p.map c.warp) (c.warp s).start := by
  unfold Edge.holds at old ⊢
  rw [List.getElem?_map]
  cases hv : p[e.source]? with
  | none => rw [hv] at old; contradiction
  | some u =>
    rw [hv] at old
    cases h : e.anchor <;> simp [Edge.accepts,warp,Slot.finish,h] at old ⊢
    · exact ⟨old.1,c.reserve old.2⟩
    exact ⟨old.1,by rw [Nat.add_assoc]; exact c.reserve (by rw [← Nat.add_assoc]; exact old.2)⟩

variable [DecidableEq R] {cap limit : Supply R} {js : List (Job R)}

theorem place (ok : Legal cap .single js p) : placed .single js (p.map c.warp) := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true (by rw [List.length_map,ok.length]),List.all_eq_true.mpr ?_⟩
  rintro ⟨j,u⟩ mem
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  simp only [List.zip,List.getElem?_zipWith,List.getElem?_map] at hit
  cases h : js[i]? <;> cases v : p[i]? <;> simp [h,v] at hit
  rename_i y z
  obtain ⟨rfl,rfl⟩ := hit
  obtain ⟨job,key,valid,edges⟩ := ok.slot v
  obtain rfl := Option.some.inj (key.symm.trans h)
  obtain ⟨allowed,uses⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨route,release,delay⟩ := of_decide_eq_true allowed
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨route,Nat.le_trans release
    (c.later z.start),delay⟩,uses⟩,List.all_eq_true.mpr ?_⟩
  intro e m
  exact c.edge (edges e m)

theorem draws (instant : Immediate p) (u : R) (t : Nat) :
    load (footprint .single (p.map c.warp)) u t =
      if c.live t then load (footprint .single p) u (c.count t) else 0 := by
  induction p with
  | nil => simp [footprint,load,demand]
  | cons s p ih =>
    obtain ⟨draw,tail⟩ := List.forall_mem_cons.mp instant
    have one : load ((c.warp s).draws .single) u t =
        if c.live t then load (s.draws .single) u (c.count t) else 0 := by
      simp only [load,Slot.draws,demand,List.map_map]
      have when (v : Draw R) (m : v ∈ s.route.uses) :
          c.atTick s.start + v.tick = t ↔ c.live t ∧ s.start + v.tick = c.count t := by
        simp only [draw _ m,Nat.add_zero,atLive]
      by_cases h : c.live t = true
      · rw [if_pos h]
        congr 1
        apply List.map_congr_left
        intro v m
        simp [warp,Workload.phase,when v m,h]
      rw [if_neg h]
      have zeros (xs : List (Draw R)) : (xs.map (fun _ => 0 : Draw R → Nat)).sum = 0 := by
        induction xs with
        | nil => rfl
        | cons x xs ih => simp [ih]
      refine Eq.trans ?_ (zeros s.route.uses)
      congr 1
      apply List.map_congr_left
      intro v hv
      simp [warp,Workload.phase,when v hv,h]
    change load (_ ++ footprint .single (p.map c.warp)) _ _ = ite _ (load (_ ++ footprint .single p) _ _) _
    rw [load_append,load_append,one,ih tail]
    split <;> rfl

theorem resource (instant : Immediate p) (paid : Fits cap (footprint .single p))
    (fund : ∀ u i, cap u i ≤ limit u (c.atTick i)) :
    Fits limit (footprint .single (p.map c.warp)) := by
  intro r t
  rw [c.draws instant]
  split
  · next live =>
    have h := fund r (c.count t)
    rw [of_decide_eq_true live] at h
    exact Nat.le_trans (paid ..) h
  exact Nat.zero_le _

def Instant (jobs : List (Job R)) :=
  ∀ j ∈ jobs, ∀ route ∈ j.routes, ∀ draw ∈ route.uses, draw.tick = 0

variable {jobs : X → List (Job R)} {plan : X → Plan R} {xs : List X}

theorem paidBatch (ok : Batch cap jobs plan xs d)
    (simple : ∀ x ∈ xs, Immediate (plan x))
    (fund : ∀ u i, cap u i ≤ limit u (c.atTick i)) :
    Batch limit jobs (fun x => (plan x).map c.warp) xs (c.endAt d) := by
  have localFacts (x) (mem : x ∈ xs) (q : Slot R) (atQ : q ∈ plan x) :
      0 < q.route.duration ∧ ∀ u ∈ q.route.uses, u.tick = 0 := by
    obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp atQ
    obtain ⟨_,_,valid,_⟩ := (ok.localFit x mem).slot h
    obtain ⟨_,_,pos⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1
    exact ⟨pos,simple x mem q atQ⟩
  have time (s) (m : s ∈ xs.flatMap plan) :
      0 < s.route.duration ∧ ∀ u ∈ s.route.uses, u.tick = 0 := by
    obtain ⟨x,hx,atS⟩ := List.mem_flatMap.mp m
    exact localFacts x hx _ atS
  have same : xs.flatMap (fun x => (plan x).map c.warp) = (xs.flatMap plan).map c.warp :=
    (List.map_flatMap ..).symm
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have localOk := ok.localFit x hx
    exact ⟨localOk.valid,c.place localOk,c.resource (fun s m => (localFacts x hx s m).2)
      localOk.resources fund⟩
  · rw [same]
    exact c.resource (fun s m => (time s m).2) ok.pooled fund
  rw [same]
  exact c.finishes ok.done (fun s m => (time s m).1)

theorem batch (ok : Batch cap jobs plan xs d)
    (simple : ∀ x ∈ xs, Instant (jobs x))
    (fund : ∀ u i, cap u i ≤ limit u (c.atTick i)) :
    Batch limit jobs (fun x => (plan x).map c.warp) xs (c.endAt d) := by
  refine c.paidBatch ok ?_ fund
  intro x mem q atQ
  obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp atQ
  obtain ⟨j,k,valid,_⟩ := (ok.localFit x mem).slot h
  have allowed := (of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1).1
  exact simple x mem j (List.mem_iff_getElem?.mpr ⟨_,k⟩) _ allowed

end Accelerando.Joint.Cadence
