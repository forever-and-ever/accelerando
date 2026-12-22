import Std

namespace Accelerando.Joint

/-- Time bounds on individual instructions, after forgetting issue
    order, dependencies, resource calendars and retirement width. -/
structure Reorder (length capacity : Nat) where
  rename : Nat → Nat
  retire : Nat → Nat
  enter : ∀ i j, i ≤ j → j < length → rename i ≤ rename j
  leave : ∀ i j, i ≤ j → j < length → retire i ≤ retire j
  fits : ∀ t (live : List Nat), live.Nodup →
    (∀ i ∈ live, i < length ∧ rename i ≤ t ∧ t < retire i) → live.length ≤ capacity

theorem Reorder.leash {n cap i j : Nat} (r : Reorder n cap)
    (gap : i+cap ≤ j) (endAt : j < n) : r.retire i ≤ r.rename j := by
  apply Nat.le_of_not_gt
  intro early
  have fit := r.fits (r.rename j) (List.range' i (cap+1)) (List.nodup_range' 1) (by
    intro k h
    obtain ⟨l,lt,e⟩ := List.mem_range'.mp h
    rw [Nat.one_mul] at e
    exact ⟨by omega,r.enter _ _ (by omega) endAt,
      Nat.lt_of_lt_of_le early (r.leave _ _ (by omega) (by omega))⟩)
  rw [List.length_range'] at fit
  omega

/-- An optimistic projection of a schedule on a trace with explicit
    authorizations. `load` may omit reads and round down durations. -/
structure Leash {I K : Type} (xs : List I) (need : K → Prop)
    (hint : I → K → Prop) (load : I → K → Nat → Prop) (capacity transit deadline : Nat) where
  rob : Reorder xs.length capacity
  send : K → Nat
  paid : ∀ k, need k → send k + transit ≤ deadline
  explicit : ∀ k, need k → ∃ i a, xs[i]? = some a ∧ hint a k ∧ rob.rename i < send k
  waits : ∀ i a, xs[i]? = some a → ∀ k δ, load a k δ → send k + transit + δ ≤ rob.retire i

namespace Leash
variable {I K : Type} {xs : List I} {need : K → Prop} {hint : I → K → Prop}
  {load : I → K → Nat → Prop} {cap τ d δ : Nat}

def Link (xs : List I) (hint : I → K → Prop) (load : I → K → Nat → Prop)
    (cap δ : Nat) (x y : K) :=
  ∃ i a, xs[i]? = some a ∧ load a x δ ∧ ∀ j b, xs[j]? = some b → hint b y → i+cap ≤ j

variable (s : Leash xs need hint load cap τ d)

theorem hold {x y : K} (active : need y) (link : Link xs hint load cap δ x y) :
    s.send x + (τ+δ+1) ≤ s.send y := by
  obtain ⟨i,a,atI,read,apart⟩ := link
  obtain ⟨j,b,atJ,req,after⟩ := s.explicit y active
  have := s.waits _ _ atI x δ read
  have := s.rob.leash (apart j b atJ req) (List.getElem?_eq_some_iff.mp atJ).choose
  omega

include s in
theorem chain (key : Nat → K) (n : Nat) (active : ∀ i, i ≤ n → need (key i))
    (step : ∀ i, i < n → Link xs hint load cap δ (key i) (key (i+1))) :
    n * (τ+δ+1) + τ ≤ d := by
  have progress (i : Nat) (hi : i ≤ n) : i * (τ+δ+1) ≤ s.send (key i) := by
    induction i with
    | zero => rw [Nat.zero_mul]; exact Nat.zero_le _
    | succ i ih =>
      rw [Nat.succ_mul]
      exact Nat.le_trans (Nat.add_le_add_right (ih (by omega)) _)
        (s.hold (active _ hi) (step i hi))
  exact Nat.le_trans (Nat.add_le_add_right (progress n (Nat.le_refl _)) _)
    (s.paid _ (active n (Nat.le_refl _)))

end Leash
end Accelerando.Joint
