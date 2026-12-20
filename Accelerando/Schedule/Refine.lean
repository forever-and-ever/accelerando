import Accelerando.Schedule.Frontier

namespace Accelerando.Joint

variable {R T : Type}

structure Front (T R : Type) where
  stages : T → List (Job R)
  gates : T → Nat → List Edge

def Edge.move (k : Nat) (e : Edge) : Edge := {e with source := k + e.source}

def Job.attach (j : Job R) (k : Nat) (edges : List Edge) : Job R :=
  {j with needs := j.needs.map (Edge.move k) ++ edges}

def Model.prepend (m : Model T R) (f : Front T R) : Model T R where
  supply := m.supply
  lower t := f.stages t ++ (m.lower t).zipIdx.map fun (j,i) =>
    j.attach (f.stages t).length (f.gates t i)

variable [DecidableEq R] {m : Model T R} {f : Front T R} {t : T} {p : Plan R}

theorem load_append (a b : List (Draw R)) (r : R) (tick : Nat) :
    load (a ++ b) r tick = load a r tick + load b r tick := by simp [load,demand]

theorem erase_load (w : Workload) (p : Plan R) (k : Nat) (r : R) (tick : Nat) :
    load (footprint w (p.drop k)) r tick ≤ load (footprint w p) r tick := by
  have split : footprint w p = footprint w (p.take k) ++ footprint w (p.drop k) := by
    simpa only [footprint,List.take_append_drop] using
      (List.flatMap_append (xs := p.take k) (ys := p.drop k) (f := fun s : Slot R => s.draws w))
  rw [split,load_append]
  exact Nat.le_add_left _ _

theorem Front.erase (h : Legal m.supply .single ((m.prepend f).lower t) p) :
    Legal m.supply .single (m.lower t) (p.drop (f.stages t).length) := by
  let k := (f.stages t).length
  refine ⟨h.valid,?_,fun r tick => Nat.le_trans (erase_load ..) (h.resources r tick)⟩
  have len : p.length = k + (m.lower t).length := by simpa [Model.prepend,k] using h.length
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,List.all_eq_true.mpr ?_⟩
  · rw [List.length_drop,len,Nat.add_sub_cancel_left]
  rintro ⟨j,s⟩ pair
  obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp pair
  rw [List.zip,List.getElem?_zipWith] at found
  cases job : (m.lower t)[i]? <;> simp only [job] at found
  · contradiction
  cases slot : (p.drop k)[i]? with
  | none => rw [slot] at found; contradiction
  | some a =>
    rw [slot] at found
    cases found
    rw [List.getElem?_drop] at slot
    obtain ⟨big,get,valid,edges⟩ := h.slot slot
    simp only [Model.prepend, List.getElem?_append_right (show
      (f.stages t).length ≤ k + i from Nat.le_add_right _ _),
      show k + i - (f.stages t).length = i from Nat.add_sub_cancel_left _ _,
      List.getElem?_map,List.getElem?_zipIdx,job,Nat.zero_add,Option.map_some,
      Option.some.injEq] at get
    subst big
    apply Bool.and_eq_true_iff.mpr
    refine ⟨valid,List.all_eq_true.mpr ?_⟩
    intro e mem
    have holds := edges (e.move k) (List.mem_append_left _ (List.mem_map_of_mem mem))
    simp only [Edge.holds,Edge.move,List.getElem?_drop,k] at holds ⊢
    exact holds

theorem Front.refines (m : Model T R) (f : Front T R) : (m.prepend f).Refines m := by
  constructor
  · rintro t d ⟨p,ok,_,done⟩
    exact ⟨_,Front.erase ok,trivial,fun s mem => done s (List.mem_of_mem_drop mem)⟩
  intro t time batch ok
  let k := (f.stages t).length
  refine ⟨batch.map (List.drop k),List.length_map _,ok.positive,?_,?_,?_⟩
  · simpa using ok.busy
  · intro s mem
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp mem
    exact Front.erase (ok.copies _ h)
  intro r tick
  refine Nat.le_trans ?_ (ok.pooled r tick)
  clear ok
  induction batch with
  | nil => exact Nat.le_refl _
  | cons u us ih =>
    simp only [List.map_cons,List.flatten_cons,footprint,List.flatMap_append,load_append]
    exact Nat.add_le_add (erase_load _ _ _ _ _) ih

theorem Model.relax {big small : Model T R} (same : big.lower = small.lower)
    (supply : ∀ r t, big.supply r t ≤ small.supply r t) : big.Refines small := by
  have weaken {t : T} {p : Plan R} (h : Legal big.supply .single (big.lower t) p) :
      Legal small.supply .single (small.lower t) p :=
    ⟨h.valid,by rw [← same]; exact h.covers,fun r i => Nat.le_trans (h.resources r i) (supply _ _)⟩
  constructor
  · rintro t d ⟨p,h,_,done⟩
    exact ⟨p,weaken h,trivial,done⟩
  intro t d ps h
  exact ⟨ps,rfl,h.positive,h.busy,fun p mem => weaken (h.copies p mem),
    fun r i => Nat.le_trans (h.pooled _ _) (supply _ _)⟩

theorem Model.Refines.trans {U V : Type} [DecidableEq U] [DecidableEq V]
    {a : Model T R} {b : Model T U} {c : Model T V}
    (ab : a.Refines b) (bc : b.Refines c) : a.Refines c := by
  refine ⟨bc.latency.trans ab.latency,?_⟩
  intro t p batch h
  obtain ⟨mid,len,ok⟩ := ab.train _ _ _ h
  obtain ⟨out,eq,got⟩ := bc.train _ _ _ ok
  exact ⟨out,eq.trans len,got⟩

end Accelerando.Joint
