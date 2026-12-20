import Accelerando.Schedule.Pace
import Accelerando.Schedule.Ribbon

namespace Accelerando.Joint
variable {R I : Type} [DecidableEq R]

/-- Compare cell totals. Neither the number of jobs nor their
    decomposition into individual reservations has to agree. -/
def Under (actual budget : Plan R) :=
  Fits (load (footprint .single budget)) (footprint .single actual)

namespace Under
variable {a b c d : Plan R}

theorem refl (a : Plan R) : Under a a := fun _ _ => Nat.le_refl _

theorem trans (ab : Under a b) (bc : Under b c) : Under a c :=
  fun r t => Nat.le_trans (ab r t) (bc r t)

theorem thin (h : a.Sublist b) : Under a b :=
  Fits.thin (refl b) (footprint_sublist h _)

theorem perm (h : a.Perm b) : Under a b :=
  fun _ _ => by
    unfold load footprint
    rw [demand_bind,demand_bind,demand_perm _ h]
    exact Nat.le_refl _

theorem append (ab : Under a b) (cd : Under c d) : Under (a ++ c) (b ++ d) := by
  intro r t
  simp only [footprint,List.flatMap_append,load_append]
  exact Nat.add_le_add (ab r t) (cd r t)

theorem flat {xs : List I} {f g : I → Plan R} (h : ∀ x ∈ xs, Under (f x) (g x)) :
    Under (xs.flatMap f) (xs.flatMap g) := by
  induction xs with
  | nil => exact refl _
  | cons i is ih =>
    rw [List.forall_mem_cons] at h
    exact append h.1 (ih h.2)

theorem exchange (a b c : Plan R) : Under (a ++ b ++ c) (a ++ c ++ b) := by
  intro r t
  simp only [footprint,List.flatMap_append,load_append]
  omega

/-- Capacity forgets both order within a panel and interleaving
    between panels. Dependence checking forgets neither. -/
theorem distribute (xs : List I) (f g : I → Plan R) (r : R) (t : Nat) :
    load (footprint .single (xs.flatMap fun i => f i ++ g i)) r t =
    load (footprint .single (xs.flatMap f ++ xs.flatMap g)) r t := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    simp only [List.flatMap_cons,footprint,List.flatMap_append,load_append] at ih ⊢
    omega

theorem indexed {J : Type} {a : Loom I R} {b : Loom J R} (f : I → J)
    (unique : a.keys.Nodup) (into : ∀ i ∈ a.keys, f i ∈ b.keys)
    (inj : ∀ i ∈ a.keys, ∀ j ∈ a.keys, f i = f j → i = j)
    (same : ∀ i ∈ a.keys, a.slot i = b.slot (f i)) :
    Under a.plan b.plan :=
  Loom.embed (refl b.plan) f unique into inj same

omit [DecidableEq R] in
private theorem finite (ds : List (Draw R)) : ∃ n, ∀ d ∈ ds, d.tick < n := by
  induction ds with
  | nil => exact ⟨0,by simp⟩
  | cons d ds ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨d.tick+1+n,List.forall_mem_cons.mpr ⟨by omega,fun u hu => by have := h _ hu; omega⟩⟩

private theorem pick (x n : Nat) (lt : x < n) (f : Nat → Nat) :
    demand (fun t => if x = t then f t else 0) (List.range n) = f x := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [List.range_succ,demand_append]
    by_cases h : x = n
    · subst x
      have off : ∀ i ∈ List.range n, (if n = i then f i else 0) = 0 :=
        fun _ hi => if_neg (Nat.ne_of_gt (List.mem_range.mp hi))
      simp only [demand,List.map_congr_left off]
      simp [List.map_const']
    simp [ih (by omega),show demand (fun t => if x = t then f t else 0) [n] = 0 by
      simp [demand,h]]

private theorem collect (ds : List (Draw R)) (stamp : Nat → Nat) (r : R) (t n : Nat)
    (short : ∀ d ∈ ds, d.tick < n) :
    load (ds.map fun d => {d with tick := stamp d.tick}) r t =
      demand (fun j => if stamp j = t then load ds r j else 0) (List.range n) := by
  induction ds with
  | nil => simp [load,demand,List.map_const']
  | cons d ds ih =>
    rw [List.forall_mem_cons] at short
    rw [List.map_cons,← List.singleton_append,load_append,ih short.2]
    have key : load [{d with tick := stamp d.tick}] r t =
        demand (fun j => if d.tick = j then
          (if d.unit = r ∧ stamp j = t then d.amount else 0) else 0) (List.range n) := by
      rw [pick d.tick n short.1 (fun j => if d.unit = r ∧ stamp j = t then d.amount else 0)]
      simp [load,demand]
    rw [key]
    generalize List.range n = xs
    induction xs with
    | nil => rfl
    | cons j js rest =>
      have split : (if stamp j = t then load (d :: ds) r j else 0) =
          (if d.tick = j then if d.unit = r ∧ stamp j = t then d.amount else 0 else 0) +
          (if stamp j = t then load ds r j else 0) := by
        by_cases p : stamp j = t <;> by_cases q : d.tick = j <;> simp [p,q,load,demand]
      simp only [demand,List.map_cons,List.sum_cons,split] at rest ⊢
      omega

/-- Coalescing several ticks cannot invalidate substitution. In
    particular no wraparound at a periodic boundary can do so. -/
theorem push (ab : Under a b) (stamp : Nat → Nat) :
    Fits (load ((footprint .single b).map fun d => {d with tick := stamp d.tick}))
      ((footprint .single a).map fun d => {d with tick := stamp d.tick}) := by
  obtain ⟨n,h⟩ := finite (footprint .single a ++ footprint .single b)
  rw [List.forall_mem_append] at h
  intro r t
  rw [collect _ stamp r t n h.1,collect _ stamp r t n h.2]
  apply demand_mono
  intro j _
  split
  · exact ab r j
  exact Nat.le_refl _

theorem fold (ab : Under a b) (w : Workload) :
    Fits (load (footprint w b)) (footprint w a) := by
  simpa only [footprint,List.map_flatMap,Slot.draws,List.map_map,Function.comp_def,
    Workload.phase] using ab.push w.phase

theorem delay (ab : Under a b) (k : Nat) :
    Under (a.map (Slot.delay k)) (b.map (Slot.delay k)) := by
  unfold Under
  simpa only [footprint,List.flatMap_map,List.map_flatMap,Slot.delay,Slot.draws,
    List.map_map,Function.comp_def,Workload.phase,Nat.add_assoc] using ab.push (k+·)

end Under
end Accelerando.Joint
