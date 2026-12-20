import Accelerando.Schedule.Slack

namespace Accelerando.Joint

variable {I J R : Type}

theorem demand_append (f : I → Nat) (a b : List I) :
    demand f (a ++ b) = demand f a + demand f b := by simp [demand]

theorem demand_bind (f : J → Nat) (xs : List I) (g : I → List J) :
    demand f (xs.flatMap g) = demand (fun x => demand f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons,demand_append,ih]
    rfl

theorem demand_mono {xs : List I} {f g : I → Nat} (le : ∀ i ∈ xs, f i ≤ g i) :
    demand f xs ≤ demand g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.forall_mem_cons] at le
    exact Nat.add_le_add le.1 (ih le.2)

/-- Only occurrences with a nonzero bill need distinct tickets. -/
theorem demand_embed {xs : List I} {ys : List J} {f : I → Nat} {g : J → Nat}
    (tag : I → J) (unique : xs.Nodup)
    (paid : ∀ i ∈ xs, 0 < f i → tag i ∈ ys ∧ f i ≤ g (tag i))
    (inj : ∀ i ∈ xs, 0 < f i → ∀ j ∈ xs, 0 < f j → tag i = tag j → i = j) :
    demand f xs ≤ demand g ys := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons i is ih =>
    rw [List.nodup_cons] at unique
    rw [List.forall_mem_cons] at paid inj
    have step {zs : List J} (ok : ∀ j ∈ is, 0 < f j → tag j ∈ zs ∧ f j ≤ g (tag j)) :=
      ih unique.2 ok (fun j hj z k hk w =>
      inj.2 _ hj z _ (List.mem_cons_of_mem _ hk) w)
    change f i + demand f is ≤ _
    by_cases pos : 0 < f i
    · obtain ⟨mem,le⟩ := paid.1 pos
      obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp mem
      have rest : demand f is ≤ demand g (a ++ b) := by
        apply step
        intro j hj w
        obtain ⟨other,small⟩ := paid.2 j hj w
        refine ⟨?_,small⟩
        rw [List.mem_append,List.mem_cons] at other
        rcases other with l | eq | r
        · exact List.mem_append_left _ l
        · exact False.elim (unique.1 ((inj.1 pos _ (List.mem_cons_of_mem _ hj) w eq.symm).symm ▸ hj))
        exact List.mem_append_right _ r
      rw [demand_append] at rest ⊢
      change _ ≤ demand g a + (g (tag i) + demand g b)
      omega
    rw [Nat.eq_zero_of_not_pos pos,Nat.zero_add]
    exact step paid.2

/-- A calendar has names for its slots so placements can use them in
    any order. It knows nothing of the graph's producer constraints. -/
structure Loom (I R : Type) where
  keys : List I
  slot : I → Slot R

namespace Loom

def plan (a : Loom I R) : Plan R := a.keys.map a.slot

def stack (a : Loom I R) (b : Loom J R) : Loom (I ⊕ J) R :=
  ⟨a.keys.map .inl ++ b.keys.map .inr, Sum.elim a.slot b.slot⟩

def copies (a : Loom I R) (n : Nat) (start : Nat → Nat) : Loom (Nat × I) R :=
  ⟨(List.range n).flatMap fun k => a.keys.map fun i => (k,i),
   fun (k,i) => {(a.slot i) with start := start k + (a.slot i).start}⟩

theorem plan_stack (a : Loom I R) (b : Loom J R) :
    (a.stack b).plan = a.plan ++ b.plan := by simp [stack,plan,Function.comp_def]

theorem key_repeat {a : Loom I R} {n : Nat} {start : Nat → Nat} {i : I} {k : Nat} :
    (k,i) ∈ (a.copies n start).keys ↔ k < n ∧ i ∈ a.keys := by
  simp [copies,List.mem_flatMap]

variable [DecidableEq R] {cap : Supply R} {a : Loom I R} {b : Loom J R}
    {w : Workload}

theorem fare (a : Loom I R) (w : Workload) (r : R) (t : Nat) :
    load (footprint w a.plan) r t =
      demand (fun i => load ((a.slot i).draws w) r t) a.keys := by
  unfold load footprint plan
  rw [List.flatMap_map,demand_bind]

theorem embed (h : Fits cap (footprint w b.plan))
    (f : I → J) (unique : a.keys.Nodup)
    (into : ∀ i ∈ a.keys, f i ∈ b.keys)
    (inj : ∀ i ∈ a.keys, ∀ j ∈ a.keys, f i = f j → i = j)
    (same : ∀ i ∈ a.keys, a.slot i = b.slot (f i)) :
    Fits cap (footprint w a.plan) := by
  intro r t
  refine Nat.le_trans ?_ (h r t)
  rw [fare,fare]
  exact demand_embed f unique
    (fun i hi _ => ⟨into _ hi,by rw [same _ hi]; exact Nat.le_refl _⟩)
    (fun i hi _ j hj _ => inj i hi j hj)

theorem stack_fits (a : Loom I R) (b : Loom J R) (x y : Supply R)
    (first : Fits x (footprint w a.plan)) (second : Fits y (footprint w b.plan))
    (room : ∀ r t, x r t + y r t ≤ cap r t) :
    Fits cap (footprint w (a.stack b).plan) := by
  rw [plan_stack,footprint,List.flatMap_append]
  intro r t
  rw [load_append]
  exact Nat.le_trans (Nat.add_le_add (first r t) (second r t)) (room _ _)

omit [DecidableEq R] in
private theorem draws (a : Loom I R) (n : Nat) (s : Nat → Nat) (w : Workload) :
    footprint w (a.copies n s).plan = (List.range n).flatMap fun k =>
      (footprint .single a.plan).map fun d => {d with tick := w.phase (s k + d.tick)} := by
  simp only [copies,plan,footprint,List.map_flatMap,List.map_map,List.flatMap_assoc,
    List.flatMap_map,Slot.draws,Function.comp_def,Workload.phase,Nat.add_assoc]

private theorem allot (n : Nat) (s : Nat → Nat) (u v : Workload)
    (fixed : ∀ r t, cap r t = cap r 0) (h : Fits cap (footprint u a.plan))
    (pick : ∀ t, ∃ t₀, ∀ d ∈ footprint .single a.plan, ∀ i < n,
      v.phase (s i + d.tick) = t → u.phase d.tick = t₀)
    (one : ∀ d ∈ footprint .single a.plan, ∀ i < n, ∀ j < n,
      v.phase (s i + d.tick) = v.phase (s j + d.tick) → i = j) :
    Fits cap (footprint v (a.copies n s).plan) := by
  intro r t
  obtain ⟨b,own⟩ := pick t
  rw [fixed,← fixed r b]
  refine Nat.le_trans ?_ (h r b)
  have fold : footprint u a.plan =
      (footprint .single a.plan).map fun d => {d with tick := u.phase d.tick} := by
    simp [footprint,Slot.draws,List.map_flatMap,Function.comp_def,Workload.phase]
  rw [draws,fold]
  let ds := footprint .single a.plan
  let charge := fun (k : Nat) (d : Draw R) =>
    if d.unit = r ∧ v.phase (s k + d.tick) = t then d.amount else 0
  have swap (hs : List Nat) (xs : List (Draw R)) :
      demand (fun k => demand (charge k) xs) hs =
        demand (fun d => demand (fun k => charge k d) hs) xs := by
    induction xs with
    | nil => induction hs <;> simp_all only [demand,List.map_nil,List.map_cons,List.sum_nil,List.sum_cons,Nat.zero_add]
    | cons x xs ih =>
      change demand (fun k => charge k x + demand (charge k) xs) hs =
        demand (fun k => charge k x) hs + demand (fun d => demand (fun k => charge k d) hs) xs
      rw [← ih]
      clear ih
      induction hs with
      | nil => rfl
      | cons k ks prev =>
        simp only [demand,List.map_cons,List.sum_cons] at prev ⊢
        omega
  unfold load
  rw [demand_bind]
  simp only [demand,List.map_map,Function.comp_def]
  change demand (fun k => demand (charge k) ds) _ ≤ demand _ ds
  rw [swap]
  apply demand_mono
  intro d hd
  change demand (fun k => charge k d) (List.range n) ≤ _
  let g := fun (_ : Unit) => if d.unit = r ∧ u.phase d.tick = b then d.amount else 0
  suffices demand (fun k => charge k d) (List.range n) ≤ demand g [()] by
    simpa [g,demand] using this
  refine demand_embed (fun _ => ()) List.nodup_range ?_ ?_
  · intro k hk paid
    simp only [charge] at paid ⊢
    split at paid
    · next hit => simp [g,hit.1,hit.2,own _ hd _ (List.mem_range.mp hk) hit.2]
    contradiction
  intro i hi pi j hj pj _
  apply one _ hd i (List.mem_range.mp hi) j (List.mem_range.mp hj)
  simp only [charge] at pi pj
  split at pi <;> split at pj <;> first | contradiction | grind

/-- Replicate a periodic motif without assuming reservations finish
    inside the motif. A reservation can cross many boundaries. -/
theorem fill {p : Nat} (pos : 0 < p) (n : Nat)
    (fixed : ∀ r t, cap r t = cap r 0)
    (h : Fits cap (footprint (.periodic p) a.plan)) :
    Fits cap (footprint (.periodic (n*p)) (a.copies n (· * p)).plan) := by
  apply allot n _ (.periodic p) _ fixed h
  · refine fun t => ⟨t%p,?_⟩
    rintro d _ i _ rfl
    simp [Workload.phase,Nat.mod_mul_left_mod]
  intro d _ i hi j hj eq
  obtain ⟨k,l,e⟩ := Nat.mod_eq_mod_iff.mp eq
  have scaled : i * p + k * (n*p) = j * p + l * (n*p) := by omega
  rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.add_mul,← Nat.add_mul] at scaled
  have small := congrArg (· % n) (Nat.mul_right_cancel pos scaled)
  simpa [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using small

/-- A schedule with no overhang can also use unequally spaced windows. -/
theorem space {width p n : Nat} {s : Nat → Nat}
    (fixed : ∀ r t, cap r t = cap r 0)
    (h : Fits cap (footprint .single a.plan))
    (short : ∀ d ∈ footprint .single a.plan, d.tick < width)
    (inside : ∀ i < n, s i + width ≤ p)
    (apart : ∀ i < n, ∀ j < n, i < j → s i + width ≤ s j) :
    Fits cap (footprint (.periodic p) (a.copies n s).plan) := by
  have unique (i j : Nat) (hi : i < n) (hj : j < n) (x y : Nat)
      (lx : x < width) (ly : y < width)
      (same : (s i + x) % p = (s j + y) % p) : i = j ∧ x = y := by
    have a₁ := inside i hi
    have a₂ := inside j hj
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at same
    have eq : i = j := by
      rcases Nat.lt_trichotomy i j with lt | eq | gt
      · have := apart i hi j hj lt
        omega
      · exact eq
      have := apart j hj i hi gt
      omega
    subst j; omega
  apply allot n s .single _ fixed h
  · intro t
    by_cases yes : ∃ i < n, ∃ x < width, (s i + x) % p = t
    · obtain ⟨i,hi,x,hx,rfl⟩ := yes
      exact ⟨x, fun d hd j hj hit => (unique j i hj hi _ _ (short _ hd) hx hit).2⟩
    exact ⟨0,fun d hd i hi hit => False.elim (yes ⟨i,hi,d.tick,short d hd,hit⟩)⟩
  exact fun d hd i hi j hj hit => (unique i j hi hj _ _ (short d hd) (short d hd) hit).1

end Loom

/-- No copy may hide behind the periodic boundary. -/
theorem Fits.unfold {p : Nat} {plan : Plan R} [DecidableEq R] {cap : Supply R}
    (pos : 0 < p) (fixed : ∀ r t, cap r t = cap r 0)
    (ok : Fits cap (footprint (.periodic p) plan)) :
    Fits cap (footprint .single plan) := by
  have small := cycle_tiles (n := 1) pos ok fixed
  simpa [tile] using small

end Accelerando.Joint
