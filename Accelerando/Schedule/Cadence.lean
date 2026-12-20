import Accelerando.Schedule.Duel

namespace Accelerando.Joint

/-- Wall tick of the k-th opening (starting at zero). No density,
    lookahead or periodicity assumption. -/
structure Cadence where
  atTick : Nat → Nat
  step : ∀ k, atTick k < atTick (k+1)

namespace Cadence
variable (c : Cadence) {i j k t : Nat}

theorem distance (h : i ≤ j) : c.atTick i + (j-i) ≤ c.atTick j := by
  induction j with
  | zero => simp at h; subst i; simp
  | succ j ih =>
    by_cases eq : i = j+1
    · simp [eq]
    have := ih (by omega)
    have := c.step j
    omega

theorem reserve (h : i + k ≤ j) : c.atTick i + k ≤ c.atTick j := by
  have := c.distance (show i ≤ j by omega)
  omega

theorem later (k : Nat) : k ≤ c.atTick k := by
  have := c.distance (Nat.zero_le k)
  omega

theorem order : c.atTick i ≤ c.atTick j ↔ i ≤ j := by
  constructor
  · intro h
    by_cases o : i ≤ j
    · exact o
    have := c.distance (show j ≤ i by omega)
    omega
  intro h
  have := c.distance h
  omega

/-- The number of openings strictly before t. -/
def count : Nat → Nat
  | 0 => 0
  | t+1 => let n := count t; if c.atTick n = t then n+1 else n

def live (t : Nat) := decide (c.atTick (c.count t) = t)

theorem ready (t : Nat) : t ≤ c.atTick (c.count t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [count]
    have := c.step (c.count t)
    split <;> omega

theorem before : i < c.count t ↔ c.atTick i < t := by
  constructor
  · intro h
    induction t with
    | zero => contradiction
    | succ t ih =>
      by_cases e : i < c.count t
      · exact Nat.lt_succ_of_lt (ih e)
      simp only [count] at h
      split at h
      · next onset =>
        rw [show i = c.count t by omega,onset]
        omega
      contradiction
  intro h
  have := c.ready t
  have : ¬ c.atTick (c.count t) ≤ c.atTick i := by omega
  rw [order] at this
  omega

theorem released : c.count t ≤ i ↔ t ≤ c.atTick i := by
  rw [← Nat.not_lt,← Nat.not_lt (a:=c.atTick i),before]

theorem current (i : Nat) : c.count (c.atTick i) = i := by
  have lo := (c.released (t:=c.atTick i) (i:=i)).mpr (Nat.le_refl _)
  have hi := c.order.mp (c.ready (c.atTick i))
  omega

theorem unit (t : Nat) : c.count (t+1) = c.count t + (c.live t).toNat := by
  simp only [live,count]
  by_cases h : c.atTick (c.count t) = t <;> simp [h]

theorem atLive : c.atTick k = t ↔ c.live t ∧ k = c.count t := by
  constructor
  · rintro rfl
    simp [live,current]
  rintro ⟨live,rfl⟩
  exact of_decide_eq_true live

theorem monotone (h : i ≤ j) : c.count i ≤ c.count j :=
  c.released.mpr (Nat.le_trans h (c.ready _))

/-- Boundary immediately after the first n openings. -/
def endAt : Nat → Nat
  | 0 => 0
  | k+1 => c.atTick k + 1

theorem deadline : c.endAt k ≤ t ↔ k ≤ c.count t := by
  cases k with
  | zero => simp [endAt]
  | succ k => exact c.before.symm

theorem lapse {d e : Nat} (gap : c.count d + k ≤ c.count (d+e))
    (regret : i ≤ c.count d + k) : c.endAt i ≤ d+e :=
  c.deadline.mpr (Nat.le_trans regret gap)

end Cadence
end Accelerando.Joint
