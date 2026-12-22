import Accelerando.Schedule.Batch

namespace Accelerando.Joint
variable {R : Type} [DecidableEq R] {cap : Supply R} {r : R}
  {ds : List (Draw R)} {d a t lag : Nat}

/-- Balance strictly before t. The supply need not be periodic. -/
def accrual (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => accrual f t + f t

private def spent (unit : R) (xs : List (Draw R)) (b : Nat) :=
  demand (fun u => if u.unit = unit ∧ u.tick < b then u.amount else 0) xs

private theorem spent.step (unit : R) (xs : List (Draw R)) (b : Nat) :
    spent unit xs (b+1) = spent unit xs b + load xs unit b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have one : (if x.unit = unit ∧ x.tick < b+1 then x.amount else 0) =
        (if x.unit = unit ∧ x.tick < b then x.amount else 0) +
        (if x.unit = unit ∧ x.tick = b then x.amount else 0) := by
      by_cases h : x.unit = unit <;> simp [h]
      split <;> split <;> split <;> omega
    simp only [spent,load,demand,List.map_cons,List.sum_cons] at ih ⊢
    rw [one,ih]
    omega

private theorem spent.closed (early : ∀ u ∈ ds, u.unit = r → t ≤ u.tick) :
    spent r ds t = 0 := by
  induction ds with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨here,later⟩ := List.forall_mem_cons.mp early
    have no : ¬(x.unit = r ∧ x.tick < t) := fun h => Nat.not_lt_of_le (here h.1) h.2
    simp only [spent,demand,List.map_cons,List.sum_cons,if_neg no,Nat.zero_add]
    exact ih later

private theorem spent.all (last : ∀ u ∈ ds, u.unit = r → u.tick < t) :
    spent r ds t = total r ds := by
  induction ds with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨here,later⟩ := List.forall_mem_cons.mp last
    have eq : (x.unit = r ∧ x.tick < t) ↔ x.unit = r := ⟨And.left,fun h => ⟨h,here h⟩⟩
    simp only [spent,total,demand,List.map_cons,List.sum_cons,eq] at ih ⊢
    rw [ih later]

theorem Fits.interval (ok : Fits cap ds)
    (beta : Nat → Nat) (increase : ∀ i, beta i + cap r i ≤ beta (i+1))
    (early : ∀ u ∈ ds, u.unit = r → a ≤ u.tick)
    (last : ∀ u ∈ ds, u.unit = r → u.tick < d) :
    total r ds ≤ beta d - beta a := by
  rw [← spent.all last]
  by_cases order : a ≤ d
  · suffices h : ∀ t, a ≤ t → spent r ds t + beta a ≤ beta t by
      have := h d order
      omega
    intro t h
    induction t with
    | zero =>
      obtain rfl : a = 0 := by omega
      rw [spent.closed early,Nat.zero_add]
      exact Nat.le_refl _
    | succ t ih =>
      by_cases eq : a = t+1
      · rw [← eq,spent.closed early,Nat.zero_add]
        exact Nat.le_refl _
      have := ih (by omega)
      have := ok r t
      have := increase t
      rw [spent.step]
      omega
  rw [spent.closed (fun u mem hit => Nat.le_trans (by omega : d ≤ a) (early u mem hit))]
  exact Nat.zero_le _

namespace Service
variable {p : Plan R}

def From (a : Nat) (p : Plan R) := ∀ s ∈ p, a ≤ s.start

theorem room (beta : Nat → Nat) (early : From a p) (done : Done p d)
    (clear : Clearance r lag p) (ok : Fits cap (footprint .single p))
    (rate : ∀ t, beta t + cap r t ≤ beta (t+1)) :
    demand (meter r) p ≤ beta (d-lag) - beta a := by
  rw [← total_use r .single]
  apply ok.interval beta rate
  · intro u mem _
    obtain ⟨s,h,x⟩ := List.mem_flatMap.mp mem
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp x
    exact Nat.le_trans (early _ h) (Nat.le_add_right ..)
  intro u mem hit
  obtain ⟨s,h,x⟩ := List.mem_flatMap.mp mem
  obtain ⟨v,used,rfl⟩ := List.mem_map.mp x
  have := clear _ h _ used hit
  have ends := done _ h
  unfold Slot.finish at ends
  change s.start + v.tick < d-lag
  omega

end Service
end Accelerando.Joint
