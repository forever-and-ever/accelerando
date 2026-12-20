import Accelerando.Schedule.Refine

namespace Accelerando.Joint

variable {R : Type} [DecidableEq R] {cap : Supply R} {base extra : List (Draw R)}

/-- Only reservations being added can violate an existing calendar. -/
def headroom (cap : Supply R) (base extra : List (Draw R)) :=
  extra.all fun u => load (base ++ extra) u.unit u.tick ≤ cap u.unit u.tick

theorem Fits.extend (ok : Fits cap base) (room : headroom cap base extra) :
    Fits cap (base ++ extra) := by
  intro r t
  by_cases present : ∃ u ∈ extra, u.unit = r ∧ u.tick = t
  · obtain ⟨u,h,rfl,rfl⟩ := present
    exact of_decide_eq_true (List.all_eq_true.mp room _ h)
  have zero : load extra r t = 0 := by
    clear room
    induction extra with
    | nil => rfl
    | cons u us ih =>
      have no : ¬(u.unit = r ∧ u.tick = t) := fun h => present ⟨u,List.mem_cons_self,h⟩
      have z := ih fun ⟨v,m,h⟩ => present ⟨v,List.mem_cons_of_mem _ m,h⟩
      simpa only [load,demand,List.map_cons,List.sum_cons,if_neg no,Nat.zero_add] using z
  rw [load_append,zero,Nat.add_zero]
  exact ok _ _

theorem load_sublist {ds es : List (Draw R)} (h : ds.Sublist es) (r : R) (t : Nat) :
    load ds r t ≤ load es r t := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)
  | cons_cons a _ ih => exact Nat.add_le_add_left ih _

/-- Reserve a controller on *every* period. Any finite thinning of the
    reservations, including a slower counter on an unrolled loop, fits. -/
theorem Fits.thin {ds es : List (Draw R)} (ok : Fits cap es)
    (le : ds.Sublist es) : Fits cap ds :=
  fun r t => Nat.le_trans (load_sublist le r t) (ok r t)

theorem Repeats.allowance {jobs : List (Job R)} {period : Nat} {train : Train R}
    (ok : Repeats cap jobs period train) (controller : Plan R)
    (room : headroom cap (footprint (.periodic period) train.flatten)
      (footprint (.periodic period) controller))
    (flat : ∀ r t, cap r t = cap r 0) (n : Nat) {charges : List (Draw R)}
    (uses : charges.Sublist
      (Joint.tile period n (footprint .single (train.flatten ++ controller)))) :
    Fits cap charges := by
  have kept := ok.pooled.extend room
  have pooled : Fits cap (footprint (.periodic period) (train.flatten ++ controller)) := by
    simpa only [footprint,List.flatMap_append] using kept
  exact (cycle_tiles ok.positive pooled flat n).thin uses

end Accelerando.Joint
