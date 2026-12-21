import Accelerando.Schedule.Sluice

namespace Accelerando.Joint.Sluice

variable {r r' : Nat → Nat} {n d i j : Nat}

def fire (s : Sluice) (r : Nat → Nat) (i : Nat) : Nat :=
  let prev := if 0 < i then fire s r (i-1) else 0
  let wait := fun b : Pool =>
    if b.channels ≤ i then fire s r (i-b.channels) + b.latency else 0
  (r i :: prev :: s.rules.map wait).max (by simp)
termination_by i
decreasing_by
  · omega
  have := b.openLane; omega

variable (s : Sluice)

private theorem maximum {xs ys : List Nat} {hx : xs ≠ []} {hy : ys ≠ []}
    (same : xs = ys) : xs.max hx = ys.max hy := by subst ys; rfl

theorem causal (same : ∀ j, j ≤ i → r j = r' j) : s.fire r i = s.fire r' i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [fire,fire.eq_def s r']
    apply maximum
    rw [same i (Nat.le_refl _)]
    congr 2
    · split
      · exact ih _ (by omega) (fun j hj => same _ (by omega))
      rfl
    apply List.map_congr_left
    intro b _
    have := b.openLane
    split
    · rw [ih (i-b.channels) (by omega) (fun j hj => same _ (by omega))]
    rfl

/-- Every start is forced by a single release and an additive chain
    of holds. The chain can switch resources on each edge. -/
theorem tight (r : Nat → Nat) (i : Nat) :
    ∃ j m t, s.Chain m t ∧ j+m ≤ i ∧ s.fire r i = r j+t := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have lower : r i ≤ s.fire r i := by
      rw [fire]; exact List.le_max_of_mem List.mem_cons_self
    have mem := List.max_mem (l:= r i ::
      (if 0 < i then s.fire r (i-1) else 0) ::
      s.rules.map (fun b => if b.channels ≤ i then s.fire r (i-b.channels)+b.latency else 0))
      (by simp)
    rw [← fire] at mem
    generalize s.fire r i = u at mem lower ⊢
    simp only [List.mem_cons,List.mem_map] at mem
    have now (eq : u = r i) : ∃ j m t, s.Chain m t ∧ j+m ≤ i ∧ u = r j+t :=
      ⟨i,0,0,.nil,Nat.le_refl _,eq⟩
    rcases mem with eq|eq|⟨b,hb,eq⟩
    · exact now eq
    · split at eq
      · obtain ⟨j,m,t,c,le,a⟩ := ih (i-1) (by omega)
        exact ⟨j,m,t,c,by omega,eq.trans a⟩
      exact now (by omega)
    split at eq
    · have := b.openLane
      obtain ⟨j,m,t,c,le,a⟩ := ih (i-b.channels) (by omega)
      refine ⟨j,b.channels+m,b.latency+t,.cons hb c,by omega,by omega⟩
    exact now (by omega)

theorem tick (r : Nat → Nat) (i : Nat) :
    r i ≤ s.fire r i ∧ (0 < i → s.fire r (i-1) ≤ s.fire r i) ∧
    ∀ b ∈ s.rules, b.channels ≤ i → s.fire r (i-b.channels)+b.latency ≤ s.fire r i := by
  rw [fire.eq_def s r i]
  refine ⟨List.le_max_of_mem List.mem_cons_self,fun h => List.le_max_of_mem ?_,
    fun b hb le => List.le_max_of_mem ?_⟩
  · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl (if_pos h).symm))
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨b,hb,if_pos le⟩))

theorem ordered (r : Nat → Nat) (le : i ≤ j) : s.fire r i ≤ s.fire r j := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step k _ ih => exact Nat.le_trans ih ((s.tick r (k+1)).2.1 (by omega))

theorem Cuts.sufficient {s : Sluice} (ok : s.Cuts r n d) : s.Serves r n d (s.fire r) := by
  refine ⟨rank ?_ id (fun _ _ _ _ eq => eq) ?_,fun i _ => (s.tick r i).1⟩
  · intro i hi
    obtain ⟨j,m,t,path,le,eq⟩ := s.tight r i
    rw [eq]; exact ok j m t path (by omega)
  intro b hb i j _ _ dist
  change i+b.channels ≤ j at dist
  exact Nat.le_trans (Nat.add_le_add_right (s.ordered r (by omega : i ≤ j-b.channels)) _)
    ((s.tick r j).2.2 b hb (by omega))

theorem meets (sorted : ∀ i j, i ≤ j → r i ≤ r j) :
    (∃ f, s.Serves r n d f) ↔ s.Cuts r n d :=
  ⟨fun ⟨_,ok⟩ => ok.cuts sorted,fun ok => ⟨_,ok.sufficient⟩⟩

end Accelerando.Joint.Sluice
