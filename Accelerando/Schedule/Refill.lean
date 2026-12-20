import Accelerando.Schedule.Cadence

namespace Accelerando.Joint

/-- Cumulative capacity. Increments need not be periodic or positive.
    No advance notice and no lower bound on long-run average. -/
structure Refill (T : Nat) where
  credit : Nat → Nat
  zero : credit 0 = 0
  mono : ∀ {a b}, a ≤ b → credit a ≤ credit b
  rate : ∀ t, credit (t+1) ≤ credit t + T
  unbounded : ∀ n, ∃ t, n < credit t

namespace Refill
variable {T i t : Nat} (v : Refill T)

include v in
theorem positive : 0 < T := by
  apply Nat.lt_of_not_ge
  intro h
  obtain ⟨k,paid⟩ := v.unbounded 0
  have none : v.credit k = 0 := by
    clear paid
    induction k with
    | zero => exact v.zero
    | succ k ih => have := v.rate k; omega
  omega

theorem trigger (i : Nat) : ∃ t, v.credit t ≤ i*T ∧ i*T < v.credit (t+1) := by
  obtain ⟨d,paid⟩ := v.unbounded (i*T)
  induction d with
  | zero => rw [v.zero] at paid; omega
  | succ d ih =>
    by_cases h : v.credit d ≤ i*T
    · exact ⟨d,h,paid⟩
    exact ih (by omega)

/-- One opening per quantized credit boundary crossed. -/
noncomputable def pulses : Cadence where
  atTick i := (v.trigger i).choose
  step i := by
    have first := (v.trigger i).choose_spec.1
    have next := (v.trigger (i+1)).choose_spec.2
    have scale : (i+1)*T = i*T+T := Nat.succ_mul i T
    apply Nat.lt_of_not_ge
    intro h
    have := v.mono (Nat.add_le_add_right h 1)
    have := v.rate (v.trigger i).choose
    omega

theorem crosses : i < v.pulses.count t ↔ i*T < v.credit t := by
  rw [Cadence.before]
  have h : v.credit (v.pulses.atTick i) ≤ i*T ∧ i*T < v.credit (v.pulses.atTick i+1) :=
    (v.trigger i).choose_spec
  constructor
  · intro before
    exact Nat.lt_of_lt_of_le h.2 (v.mono before)
  intro ready
  exact Nat.lt_of_not_ge (fun le => Nat.not_lt_of_ge (Nat.le_trans (v.mono le) h.1) ready)

theorem rounding (t : Nat) : v.credit t ≤ v.pulses.count t * T ∧
    v.pulses.count t * T < v.credit t + T := by
  constructor
  · apply Nat.le_of_not_gt
    exact fun h => Nat.lt_irrefl _ (v.crosses.mpr h)
  cases h : v.pulses.count t with
  | zero => rw [Nat.zero_mul]; have := v.positive; omega
  | succ k =>
    have lo := v.crosses (i:=k) (t:=t) |>.mp (by omega)
    rw [Nat.succ_mul]
    omega

/-- A computable test from cumulative supply, even though the time
    of the next opening need not be predictable. -/
theorem pulse (t : Nat) : v.pulses.live t =
    decide (v.pulses.count t*T < v.credit (t+1)) := by
  have h : v.pulses.count t*T < v.credit (t+1) ↔ v.pulses.live t = true := by
    rw [← v.crosses,v.pulses.unit]
    cases v.pulses.live t <;> simp
  simp [h]

theorem count (t : Nat) : v.pulses.count t = pressure (v.credit t) T := by
  have range := v.rounding t
  have pos := v.positive
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro h
    have u := v.crosses.mp h
    rw [Nat.mul_comm] at u
    exact Nat.not_lt_of_le (supplied pos) u
  unfold pressure
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul pos,Nat.succ_mul]
  omega

/-- Number of openings between arbitrary real boundaries. -/
theorem interval {a b : Nat} (h : a ≤ b) :
    (v.pulses.count b - v.pulses.count a)*T < v.credit b - v.credit a + T := by
  rw [Nat.sub_mul]
  have := v.mono h
  have := v.positive
  have := v.rounding a
  have := v.rounding b
  omega

theorem finish {n : Nat} (h : n*T ≤ v.credit t + (T-1)) : n ≤ v.pulses.count t := by
  apply Nat.le_of_not_gt
  intro early
  have lo := Nat.mul_le_mul_right T early
  rw [Nat.succ_mul] at lo
  have := v.positive
  have := v.rounding t
  omega

theorem restart {n a : Nat} (h : n*T ≤ v.credit t - v.credit a + (T-1)) (le : a ≤ t) :
    v.pulses.count a + n ≤ v.pulses.count t + 1 := by
  have pos := v.positive
  apply Nat.le_of_not_gt
  intro early
  have lo := Nat.mul_le_mul_right T early
  rw [Nat.succ_mul,Nat.succ_mul,Nat.add_mul] at lo
  have := v.mono le
  have := v.rounding a
  have := v.rounding t
  omega

def constant {r : Nat} (positive : 0 < r) (h : r ≤ T) : Refill T where
  credit t := t*r
  zero := Nat.zero_mul _
  mono le := Nat.mul_le_mul_right _ le
  rate t := by rw [Nat.succ_mul];omega
  unbounded n := ⟨n+1,Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_mul_of_pos_right _ positive)⟩

end Refill
end Accelerando.Joint
