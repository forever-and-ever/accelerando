import Accelerando.Schedule.Refill
import Accelerando.Schedule.Interrupt

namespace Accelerando.Joint
namespace Bucket

abbrev Journal := List (Draw Unit)

variable {R : Type} {T a b i : Nat} {charges : List Nat} {p : Plan R} {ds us : Journal}

def bill (charges : List Nat) (p : Plan R) : Journal :=
  charges.zipWith (fun x s => ⟨(),s.start,x⟩) p

theorem bill.totalCost (h : p.length = charges.length) :
    total () (bill charges p) = charges.sum := by
  induction charges generalizing p with
  | nil => simp [bill,total,demand]
  | cons x xs ih =>
    cases p with
    | nil => contradiction
    | cons s p =>
      rw [List.length_cons,List.length_cons] at h
      change x + total () (bill xs p) = x + xs.sum
      rw [ih (Nat.succ.inj h)]

theorem bill.mem {u : Draw Unit} (h : u ∈ bill charges p) :
    ∃ s ∈ p, u.tick = s.start := by
  induction charges generalizing p with
  | nil => contradiction
  | cons x xs ih =>
    cases p with
    | nil => contradiction
    | cons s p =>
      change u ∈ (⟨(),s.start,x⟩ : Draw Unit) :: bill xs p at h
      rcases List.mem_cons.mp h with rfl|m
      · exact ⟨_,List.mem_cons_self,rfl⟩
      obtain ⟨t,h,eq⟩ := ih m
      exact ⟨t,List.mem_cons_of_mem s h,eq⟩

def during (a b : Nat) (ds : Journal) :=
  total () (ds.filter fun u => decide (a ≤ u.tick ∧ u.tick < b))

/-- No resets between calls. Measure every interval, not just
    prefixes or a family of aligned windows. -/
def Legal (v : Refill T) (ds : Journal) :=
  ∀ a b, a ≤ b → during a b ds ≤ v.credit b - v.credit a + (T-1)

def Peak (T : Nat) (ds : Journal) := Fits (fun _ _ => T) ds

def move (c : Cadence) (u : Draw Unit) := {u with tick := c.atTick u.tick}

theorem bill.move (c : Cadence) (xs : List Nat) (p : Plan R) :
    bill xs (p.map c.warp) = (bill xs p).map (Bucket.move c) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    cases p with
    | nil => rfl
    | cons s p =>
      simp only [bill,List.zipWith_cons_cons,List.map_cons] at ih ⊢
      rw [ih]
      rfl

theorem Peak.envelope (h : Peak T ds) (a b : Nat) : during a b ds ≤ (b-a)*T := by
  unfold during
  rw [Nat.sub_mul]
  apply (Fits.thin h List.filter_sublist).interval (fun t => t*T)
  · intro t; exact Nat.le_of_eq (Nat.succ_mul t T).symm
  · intro u mem _
    exact (of_decide_eq_true (List.mem_filter.mp mem).2).1
  intro u mem _
  exact (of_decide_eq_true (List.mem_filter.mp mem).2).2

theorem moved (c : Cadence) (xs : Journal) (a b : Nat) :
    during a b (xs.map (move c)) = during (c.count a) (c.count b) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [during,List.map_cons,List.filter_cons,move,← c.before,← c.released] at ih ⊢
    split
    · simp only [total,demand,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
    exact ih

/-- A single quantizer retimes an arbitrary schedule. Accounting in
    launch order, even for jobs whose durations cross an outage. -/
theorem Peak.warp (h : Peak T ds) (v : Refill T) :
    Legal v (ds.map (move v.pulses)) := by
  intro a b ab
  rw [moved]
  have := h.envelope (v.pulses.count a) (v.pulses.count b)
  have := v.interval ab
  have := v.positive
  omega

theorem mass (le : us.Sublist ds) : total () us ≤ total () ds := by
  induction le with
  | slnil => exact Nat.le_refl _
  | cons x _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)
  | cons_cons x _ ih => exact Nat.add_le_add_left ih _

variable {v : Refill T}
theorem Legal.thin (h : Legal v ds) (le : us.Sublist ds) : Legal v us :=
  fun a b ab => Nat.le_trans (mass (le.filter _)) (h a b ab)

theorem Legal.window (h : Legal v ds) (early : ∀ u ∈ ds, a ≤ u.tick)
    (ends : ∀ u ∈ ds, u.tick < b) : total () ds ≤ v.credit b - v.credit a + (T-1) := by
  cases ds with
  | nil => exact Nat.zero_le _
  | cons d ds =>
    have ab := Nat.le_of_lt (Nat.lt_of_le_of_lt (early d List.mem_cons_self) (ends d List.mem_cons_self))
    have keep := h a b ab
    unfold during at keep
    rw [List.filter_eq_self.mpr (fun u m => decide_eq_true ⟨early u m,ends u m⟩)] at keep
    exact keep

end Bucket
end Accelerando.Joint
