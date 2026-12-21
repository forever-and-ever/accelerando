import Accelerando.Schedule.Retirement
import Accelerando.Schedule.Manifest

namespace Accelerando.Joint

/-- Positive demands sharing a residue cannot overlap. -/
theorem interleave {width count n : Nat} {f : Nat → Nat} (positive : 0 < count)
    (cost : ∀ i, i < n → f i ≤ width)
    (apart : ∀ i j, i+count ≤ j → j < n → 0 < f i → 0 < f j → False) :
    demand f (List.range n) ≤ count*width := by
  have full : demand (fun _ : Nat => width) (List.range count) = count*width := by
    simp [demand,List.map_const',List.sum_replicate_nat]
  rw [← full]
  apply demand_embed (·%count) List.nodup_range
  · exact fun i mem _ => ⟨List.mem_range.mpr (Nat.mod_lt _ positive),cost i (List.mem_range.mp mem)⟩
  intro i hi x j hj y eq
  rcases Nat.lt_trichotomy i j with lt|same|gt
  · exact (apart i j (Pool.pitch eq lt) (List.mem_range.mp hj) x y).elim
  · exact same
  exact (apart j i (Pool.pitch eq.symm gt) (List.mem_range.mp hi) y x).elim

open Scoreboard

variable {G R : Type} [DecidableEq R]

private theorem present {X : Type} {f : X → Nat} {xs : List X} (paid : 0 < demand f xs) :
    ∃ x ∈ xs, 0 < f x := by
  induction xs with
  | nil => exact False.elim (Nat.lt_irrefl _ paid)
  | cons x xs ih =>
    change 0 < f x + demand f xs at paid
    by_cases h : 0 < f x
    · exact ⟨x,List.mem_cons_self,h⟩
    obtain ⟨y,mem,c⟩ := ih (by omega)
    exact ⟨y,List.mem_cons_of_mem x mem,c⟩

def seats (s : Score G R) (c : Cadence) (unit : R) (t : Nat) :=
  live c s.age t (bundles unit s.tile)

def releaseSlots (s : Score G R) (c : Cadence) (unit : R) (t : Nat) :=
  flush c s.age t (bundles unit s.tile)

/-- A finite reorder store shared across contexts. The trace and
    placements must be exactly the ones admitted by the core. -/
structure Quarters (unit : R) (score : Nat → Score G R) (clock : Nat → Cadence)
    (work : Nat → Plan R) (n d entries width : Nat) : Prop where
  same : ∀ i, i < n → work i = (plan (score i).tile).map (clock i).warp
  trial : ∀ i, i < n →
    Retires (clock i) unit (score i).age (score i).span width (score i).tile
  ends : ∀ i, i < n → (clock i).atTick (score i).span ≤ d
  frees : ∀ t, demand (fun i => releaseSlots (score i) (clock i) unit t) (List.range n) ≤ width
  occupied : ∀ t, demand (fun i => seats (score i) (clock i) unit t) (List.range n) ≤ entries

namespace Convoy
variable [DecidableEq G] {p : Pool} (v : Convoy p)
  (r w : Nat → Nat) {score : Nat → Score G R} {cap : Supply R} {n : Nat}
  {xs : Nat → Station.Tape Nat G R} {unit : R} {age width : Nat}

/-- Retiming preserves queue size even when an instruction can
    wait arbitrarily long for a fill. -/
theorem quarters {consumed : Nat → Nat} (admit : ∀ i, i < n → v.Admitted cap (w i) (xs i) (score i) (consumed i))
    (bound : ∀ i, i < n → Bounded unit (score i).age (score i).span (score i).tile)
    (rate : ∀ t, cap unit t ≤ width) (young : ∀ i, i < n → (score i).age ≤ age) :
    Quarters unit score (fun i => v.time r w i (score i))
      (fun i => v.placement r w i (score i)) n (v.deadline r w n) (2*(age*width)) width := by
  let c := fun i => v.time r w i (score i)
  have safe := fun i hi => ((admit i hi).core.retirement (c i) (bound i hi) rate).capacity
  have endAt (i k : Nat) (hi : i < n) (lt : i < k) :
      (c i).atTick (score i).span ≤ v.deadline r w k := by
    apply v.scale.mono
    exact Nat.le_trans (Nat.add_le_add_left (admit i hi).last _) (by
      rw [← Nat.add_assoc]; exact v.room r w lt)
  refine ⟨fun _ _ => rfl,fun i hi => (admit i hi).core.retirement _ (bound i hi) rate,
    fun i hi => endAt i n hi hi,?_,?_⟩
  · intro t
    have here {i} (hi : i < n) (pos : 0 < releaseSlots (score i) (c i) unit t) :
        ∃ a, a < (score i).span ∧ (c i).atTick a = t := by
      obtain ⟨x,m,ok⟩ := present pos
      refine ⟨_,(bound i hi).last x (List.mem_filter.mp m).1,?_⟩
      split at ok
      · assumption
      omega
    rw [← Nat.one_mul width]
    refine interleave (by decide) (fun i hi => (safe i hi).retires t) ?_
    intro i j lt hj a b
    obtain ⟨u,lo,x⟩ := here (Nat.lt_trans lt hj) a
    obtain ⟨z,hi,y⟩ := here hj b
    exact v.separate r w admit lt hj lo hi (x.trans y.symm)
  intro t
  refine interleave (by decide) (fun i hi => Nat.le_trans ((safe i hi).bounded t)
    (Nat.mul_le_mul_right _ (young i hi))) ?_
  intro i j lt hj a b
  have hi : i < n := by omega
  obtain ⟨x,hx,old⟩ := present a
  obtain ⟨y,hy,new⟩ := present b
  split at old <;> try omega
  split at new <;> try omega
  rename_i active_i active_j
  have leave : t < v.deadline r w (i+1) :=
    Nat.lt_of_lt_of_le active_i.2 (Nat.le_trans
      ((c i).order.mpr (Nat.le_of_lt ((bound i hi).last x (List.mem_filter.mp hx).1)))
      (endAt i _ hi (by omega)))
  have enter := Nat.le_trans (v.contexts r w lt (admit (i+1) (by omega)).wide)
    (v.scale.mono (Nat.le_add_right _ ((score j).clock.atTick y.enter)))
  exact Nat.not_le_of_gt leave (Nat.le_trans enter active_j.1)

end Convoy
end Accelerando.Joint
