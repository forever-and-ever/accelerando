import Accelerando.Schedule.Dwell

namespace Accelerando.Joint

variable {X B : Type} {w : Nat} {atTime charge : X → Nat}

theorem Service.sequence (render : Nat → X → List B) (time : B → Nat)
    (order : ∀ a x, (render a x).Pairwise (fun b c => time b ≤ time c))
    (bounds : ∀ a x, ∀ b ∈ render a x, a/w ≤ time b ∧ time b < (a+charge x)/w)
    (a : Nat) (xs : List X) :
    ((book w atTime charge a xs).flatMap (fun x => render x.1 x.2)).Pairwise
      (fun b c => time b ≤ time c) ∧
    ∀ b ∈ (book w atTime charge a xs).flatMap (fun x => render x.1 x.2), a/w ≤ time b := by
  induction xs generalizing a with
  | nil => simp [book]
  | cons x xs ih =>
    let v := beginAt w atTime a x
    have lo : a/w ≤ v/w := Nat.div_le_div_right (Nat.le_max_left ..)
    obtain ⟨ordered,early⟩ := ih (v+charge x)
    rw [book,List.flatMap_cons,List.pairwise_append,List.forall_mem_append]
    exact ⟨⟨order _ _,ordered,fun b hb c hc =>
      Nat.le_trans (Nat.le_of_lt (bounds _ _ _ hb).2) (early _ hc)⟩,
      fun b hb => Nat.le_trans lo (bounds v _ b hb).1,
      fun b hb => Nat.le_trans lo (Nat.le_trans
        (Nat.div_le_div_right (Nat.le_add_right v _)) (early b hb))⟩

namespace Scoreboard
variable {K R : Type} [DecidableEq R]

theorem admission {z : Tile K R} {unit : R} {budget : Plan R} {d : Nat}
    (one : Stamped unit z) (funds : Under (plan z) budget)
    (limit : ∀ t, d ≤ t → load (footprint .single budget) unit t = 0)
    (b : Beat K R) (mem : b ∈ z) : b.enter < d := by
  apply Nat.lt_of_not_ge
  intro early
  have positive : 0 < load (b.front.draws .single) unit b.enter := by
    simpa [Beat.front,Slot.draws,Workload.phase,demand,load,Function.comp_def] using one b mem
  have take : [b.front].Sublist (plan z) := by
    apply List.singleton_sublist.mpr
    exact List.mem_flatMap.mpr ⟨b,mem,List.mem_cons_self⟩
  have owed := ((Under.thin take).trans funds) unit b.enter
  rw [limit _ early] at owed
  simp [footprint] at owed
  omega

theorem emptyAfter {row : Rail R} {a n width : Nat} (unit : R)
    (bound : ∀ i t, (i+1)/width ≤ t →
      load (footprint .single (row i)) unit t = 0)
    (t : Nat) (le : (a+n)/width ≤ t) :
    load (footprint .single (row.segment a n)) unit t = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Rail.split]
    have last : row.segment (a+n) 1 = row (a+n) := by simp [Rail.segment]
    rw [last]
    simp only [footprint,List.flatMap_append,load_append] at *
    rw [ih (Nat.le_trans (Nat.div_le_div_right (by omega)) le),
      bound _ _ (by rwa [Nat.add_assoc]),Nat.zero_add]

end Scoreboard
end Accelerando.Joint
