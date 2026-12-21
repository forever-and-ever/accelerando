import Accelerando.Core.Demand
import Accelerando.Schedule.Refine
import Accelerando.Schedule.Train

namespace Accelerando.Joint

/-- Replace a tick by a block. A route can draw on any nonempty
    initial segment of each assigned block. Different routes can
    scale differently on the same clock. -/
structure Dilation (R : Type) where
  stride : Nat
  pos : 0 < stride
  extra : Route R → Fin stride

namespace Dilation
variable {R : Type} (g : Dilation R)

def block (n : Nat) (a : Draw R) :=
  (List.range n).map fun j => {a with tick := g.stride*a.tick+j}

def width (r : Route R) := (g.extra r).val+1

def route (r : Route R) : Route R :=
  let n := g.width r
  let t := if r.uses.all (·.tick == 0) then r.duration-1 else g.stride*(r.duration-1)
  ⟨t+n,r.uses.flatMap (g.block n)⟩

def slot (s : Slot R) : Slot R := ⟨g.stride*s.start,g.route s.route⟩

def scale : Workload → Workload
  | .single => .single
  | .periodic p => .periodic (g.stride*p)

theorem le (r : Route R) : g.width r ≤ g.stride := (g.extra r).isLt

private theorem phase (w : Workload) {i : Nat} (hi : i < g.stride) (a : Nat) :
    (g.scale w).phase (g.stride*a+i) / g.stride = w.phase a ∧
    (g.scale w).phase (g.stride*a+i) % g.stride = i := by
  cases w <;> simp [scale,Workload.phase,Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod,
    Nat.mul_add_div g.pos,Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi]

/-- At a target tick at most one of the new draws can contribute.
    Its parent had to contribute at the old tick. This holds even
    across the seam of a periodic schedule. -/
private theorem unique (w : Workload) (a t n : Nat) (h : n ≤ g.stride)
    (amount : Nat) :
    demand (fun i => if (g.scale w).phase (g.stride*a+i) = t then amount else 0)
        (List.range n) ≤ if w.phase a = t/g.stride then amount else 0 := by
  let hit := fun i => (g.scale w).phase (g.stride*a+i) = t
  have loc (i : Nat) (u : i < n) (v : hit i) : w.phase a = t/g.stride ∧ i = t%g.stride := by
    rw [← v]
    have z := g.phase w (Nat.lt_of_lt_of_le u h) a
    exact ⟨z.1.symm,z.2.symm⟩
  by_cases some : ∃ i ∈ List.range n, hit i
  · obtain ⟨i,mem,e⟩ := some
    rw [if_pos (loc i (List.mem_range.mp mem) e).1]
    have point : ∀ j ∈ List.range n, hit j ↔ j = i := by
      intro j hj
      constructor
      · intro ok
        exact (loc j (List.mem_range.mp hj) ok).2.trans (loc i (List.mem_range.mp mem) e).2.symm
      rintro rfl;exact e
    have unit (xs : List Nat) :
        demand (fun j => if j = i then amount else 0) xs = xs.count i * amount := by
      induction xs with
      | nil => simp [demand]
      | cons x xs ih =>
        rw [List.count_cons,Nat.add_mul]
        change (if x = i then amount else 0) + demand (fun j => if j = i then amount else 0) xs = _
        rw [ih];by_cases same : x=i <;> simp [same,Nat.add_comm]
    have bound := unit (List.range n)
    rw [List.nodup_range.count,if_pos mem,Nat.one_mul] at bound
    refine Nat.le_trans ?_ (Nat.le_of_eq bound)
    apply demand_mono
    intro j hj
    simp [show (g.scale w).phase (g.stride*a+j) = t ↔ j = i from point j hj]
  have zero : demand (fun _ => 0) (List.range n) = 0 := by simp [demand,List.map_const']
  refine Nat.le_trans (m:=demand (fun _ => 0) (List.range n)) ?_ (by omega)
  refine demand_mono fun i hi => ?_
  simp [show (g.scale w).phase (g.stride*a+i) ≠ t from fun q => some ⟨i,hi,q⟩]

variable [DecidableEq R]

theorem rent (w : Workload) (s : Slot R) (u : R) (t : Nat) :
    load ((g.slot s).draws (g.scale w)) u t ≤ load (s.draws w) u (t/g.stride) := by
  simp only [load,Slot.draws,slot,route,List.map_flatMap]
  rw [demand_bind]
  unfold demand
  rw [List.map_map]
  refine demand_mono (xs:=s.route.uses) ?_
  intro x _
  by_cases ok : x.unit = u
  · simpa only [demand,block,List.map_map,Function.comp_def,ok,true_and,← Nat.add_assoc,
      ← Nat.mul_add] using! g.unique w (s.start+x.tick) t (g.width s.route) (g.le _) x.amount
  simp [block,Function.comp_def,ok,List.map_const']

theorem capacity {w : Workload} {p : Plan R} {c b : Supply R}
    (old : Fits c (footprint w p)) (enough : ∀ u t, c u (t/g.stride) ≤ b u t) :
    Fits b (footprint (g.scale w) (p.map g.slot)) := by
  intro u t
  refine Nat.le_trans ?_ (Nat.le_trans (old u (t/g.stride)) (enough u t))
  clear old
  induction p with
  | nil => exact Nat.le_refl _
  | cons s p ih =>
    simp only [List.map_cons,footprint,List.flatMap_cons,load_append] at ih ⊢
    exact Nat.add_le_add (g.rent w s u t) ih


theorem volume (s : Slot R) (u : R) :
    meter u (g.slot s) = g.width s.route * meter u s := by
  simp only [meter,slot,route,demand_bind]
  generalize g.width s.route = n
  generalize s.route.uses = xs
  induction xs with
  | nil => simp [demand]
  | cons x xs ih =>
    simp only [demand,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
    rw [ih]
    simp [block,List.map_map,Function.comp_def,List.map_const',List.sum_replicate_nat]

theorem scaled (u : R) (full : ∀ r : Route R,
    0 < meter u ⟨0,r⟩ → g.width r = g.stride) (s : Slot R) :
    meter u (g.slot s) = g.stride * meter u s := by
  rw [volume]
  by_cases zero : meter u s = 0
  · simp [zero]
  rw [full _ (Nat.pos_of_ne_zero zero)]

end Dilation
end Accelerando.Joint
