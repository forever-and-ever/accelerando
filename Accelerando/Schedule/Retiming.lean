import Accelerando.Schedule.Frame
import Accelerando.Schedule.Pace
import Accelerando.Schedule.Ribbon

namespace Accelerando.Joint

variable {I R A : Type}

def retime (lag : Nat) (door : I → Nat) (m : I → Mark R) : I → Mark R :=
  fun i => ⟨door i,(m i).issue.delay lag⟩

namespace Frame
variable {g : Frame I R} {m : I → Mark R} {xs : List I}
    {lag : Nat} {atGate : I → Nat}

/-- Retiming preserves the issue graph by name. No topological order
    or new edge-index proof is required of the permutation. -/
theorem Sound.reorder (ok : g.Sound m) (same : xs.Perm g.order)
    (sorted : xs.Pairwise fun i j => atGate i ≤ atGate j)
    (early : ∀ i ∈ xs, atGate i ≤ lag + (m i).issue.start) :
    ({g with order := xs} : Frame I R).Sound (retime lag atGate m) := by
  refine ⟨sorted,?_,?_⟩
  · intro i mem
    obtain ⟨pos,b,_,rest⟩ := ok.active i (same.mem_iff.mp mem)
    exact ⟨pos,b,early i mem,rest⟩
  intro i mem e link
  obtain ⟨here,le⟩ := ok.ready i (same.mem_iff.mp mem) e link
  refine ⟨same.mem_iff.mpr here,?_⟩
  cases h : e.anchor <;> simp only [h,retime,Slot.delay,Slot.finish] at le ⊢ <;> omega

variable [DecidableEq R]

private theorem rotate {period t x : Nat} (pos : 0 < period)
    (same : (lag+x)%period = t) :
    x%period = (t + (period - lag%period))%period := by
  rw [← same,Nat.add_comm lag x,← Nat.add_mod_mod x lag, Nat.mod_add_mod,Nat.add_assoc,
    Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt lag pos)),Nat.add_mod_right]

private theorem delay_load {p : Nat} (pos : 0 < p) (s : Slot R) (r : R) (t : Nat) :
    load ((s.delay lag).draws (.periodic p)) r t ≤
    load (s.draws (.periodic p)) r ((t+(p-lag%p))%p) := by
  simp only [Slot.delay,Slot.draws,Workload.phase,load,demand,List.map_map,
    Function.comp_def,Nat.add_assoc]
  apply demand_mono
  intro d _
  split
  · next ok => rw [if_pos ⟨ok.1,rotate pos ok.2⟩]; exact Nat.le_refl _
  exact Nat.zero_le _

theorem rotate_plan {cap : Supply R} {plan : Plan R} {p : Nat}
    (fixed : ∀ r t, cap r t = cap r 0) (pos : 0 < p) (lag : Nat)
    (ok : Fits cap (footprint (.periodic p) plan)) :
    Fits cap (footprint (.periodic p) (plan.map (Slot.delay lag))) := by
  intro r t
  let earlier := (t+(p-lag%p))%p
  rw [fixed,← fixed r earlier]
  refine Nat.le_trans ?_ (ok r earlier)
  unfold load footprint
  rw [List.flatMap_map,demand_bind,demand_bind]
  exact demand_mono fun s _ => delay_load pos s r t

private theorem idle (w : Workload) (s : Slot R) (r : R) (t : Nat)
    (free : ∀ d ∈ s.route.uses, d.unit ≠ r) : load (s.draws w) r t = 0 := by
  simp only [Slot.draws,load,demand,List.map_map,Function.comp_def]
  rw [List.map_congr_left (g := fun _ => 0) (fun d hd => if_neg (fun h => free d hd h.1))]
  simp [List.map_const']

private theorem sum_load (w : Workload) (xs : List I) (f : I → Slot R) (r : R) (t : Nat) :
    load (footprint w (xs.map f)) r t =
      demand (fun i => load ((f i).draws w) r t) xs := Loom.fare ⟨xs,f⟩ w r t

private theorem across (w : Workload) (xs : List I) (f : I → Plan R) (r : R) (t : Nat) :
    load (footprint w (xs.flatMap f)) r t =
      demand (fun i => load (footprint w (f i)) r t) xs := by
  rw [footprint,List.flatMap_assoc]
  exact demand_bind _ _ _

private theorem charges (w : Workload) (g : Frame I R) (m : I → Mark R) (r : R) (t : Nat) :
    load (footprint w (g.plan m)) r t =
      demand (fun i => load ((g.dispatch m i).draws w) r t) g.order +
      demand (fun i => load ((m i).issue.draws w) r t) g.order := by
  rw [plan,footprint,List.flatMap_append,load_append,← sum_load,← sum_load]
  rfl

variable {p : Nat} {cap : Supply R} {batch : List A}
    {place : A → I → Mark R} {gate : A → I → Nat}

/-- Replace the entire front end of a periodic train. The only new
    capacity obligation is for the replacement dispatch slots. -/
theorem transplant (first : R → Prop) (same : xs.Perm g.order)
    (fixed : ∀ r t, cap r t = cap r 0) (pos : 0 < p)
    (front : ∀ i ∈ xs, ∀ u ∈ (g.front i).uses, first u.unit)
    (back : ∀ a ∈ batch, ∀ i ∈ xs, ∀ u ∈ (place a i).issue.route.uses, ¬ first u.unit)
    (old : Fits cap (footprint (.periodic p) (batch.flatMap fun a => g.plan (place a))))
    (next : Fits cap (footprint (.periodic p) (batch.flatMap fun a =>
      xs.map fun i => ⟨gate a i,g.front i⟩))) :
    Fits cap (footprint (.periodic p) (batch.flatMap fun a =>
      ({g with order := xs} : Frame I R).plan (retime lag (gate a) (place a)))) := by
  classical
  intro r t
  rw [across]
  by_cases owns : first r
  · refine Nat.le_trans ?_ (next r t)
    rw [across]
    apply demand_mono
    intro a ha
    rw [charges,sum_load]
    have zero : ∀ i ∈ xs, load (((place a i).issue.delay lag).draws (.periodic p)) r t = 0 :=
      fun i hi => idle _ _ _ _ (fun u hu e => back a ha i hi u hu (e.symm ▸ owns))
    simp only [dispatch,retime,demand]
    rw [List.map_congr_left (g := fun _ => 0) zero]
    simp [List.map_const']
  let earlier := (t+(p-lag%p))%p
  rw [fixed,← fixed r earlier]
  refine Nat.le_trans ?_ (old r earlier)
  rw [across]
  apply demand_mono
  intro a _
  have zero : ∀ i ∈ xs, load ((⟨gate a i,g.front i⟩ : Slot R).draws (.periodic p)) r t = 0 :=
    fun i hi => idle _ _ _ _ (fun u hu e => owns (e ▸ front i hi u hu))
  rw [charges,charges]
  apply Nat.add_le_add
  · simp only [dispatch,retime,demand]
    rw [List.map_congr_left (g := fun _ => 0) zero]
    simp [List.map_const']
  rw [← demand_perm _ same]
  exact demand_mono fun _ _ => delay_load pos _ _ _

end Frame
end Accelerando.Joint
