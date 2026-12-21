import Accelerando.Schedule.Backlog
import Accelerando.Core.Demand

namespace Accelerando.Joint.Pool

/-- First launch index whose opening is not earlier than tick t. -/
def ceiling (p : Pool) (t : Nat) := (t*p.channels+p.latency-1)/p.latency

theorem round (p : Pool) (t : Nat) :
    t*p.channels ≤ p.ceiling t*p.latency ∧ p.ceiling t*p.latency < t*p.channels+p.latency := by
  unfold ceiling
  have h := Nat.mod_add_div (t*p.channels+p.latency-1) p.latency
  have := Nat.mod_lt (t*p.channels+p.latency-1) p.delayed
  rw [Nat.mul_comm p.latency] at h
  omega

namespace Booking

variable (p : Pool) (δ : Nat) (r w : Nat → Nat)

/-- A missed opening triggers a drain. It does not change previously
    booked calls, even if they have not yet finished. -/
def resume (i next : Nat) :=
  if p.ceiling (r i) ≤ next then next
  else max (p.ceiling (r i)) (if i = 0 then 0 else next+δ)

def tail : Nat → Nat
  | 0 => 0
  | i+1 => resume p δ r i (tail i) + w i

def start (i : Nat) := resume p δ r i (tail p δ r w i)

theorem endAt (i : Nat) : tail p δ r w (i+1) = start p δ r w i + w i := rfl

theorem entrance (i : Nat) :
    p.ceiling (r i) ≤ start p δ r w i ∧ tail p δ r w i ≤ start p δ r w i := by
  unfold start resume
  split
  · omega
  split
  · subst i; simp [tail]
  omega

theorem restart (i : Nat) (h : i ≠ 0) :
    start p δ r w i = tail p δ r w i ∨ tail p δ r w i + δ ≤ start p δ r w i := by
  unfold start resume
  split
  · exact Or.inl rfl
  exact Or.inr (Nat.le_max_right ..)

theorem ordered {i j : Nat} (le : i ≤ j) : tail p δ r w i ≤ tail p δ r w j := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero le]; exact Nat.le_refl _
  | succ j ih =>
    by_cases eq : i = j+1
    · rw [eq]; exact Nat.le_refl _
    rw [endAt]
    exact Nat.le_trans (ih (by omega)) (Nat.le_trans (entrance p δ r w j).2 (Nat.le_add_right ..))

theorem before {i j : Nat} (lt : i < j) : start p δ r w i + w i ≤ start p δ r w j :=
  Nat.le_trans (ordered p δ r w lt) (entrance p δ r w j).2

theorem gap {i j : Nat} (lt : i < j) (wide : ∀ k, k < j → δ ≤ w k) :
    start p δ r w i + w i = start p δ r w j ∨
    start p δ r w i + w i + δ ≤ start p δ r w j := by
  by_cases next : j = i+1
  · subst j
    exact (restart p δ r w (i+1) (by omega)).imp Eq.symm id
  have := before p δ r w (show i < i+1 by omega)
  have := before p δ r w (show i+1 < j by omega)
  have := wide (i+1) (by omega)
  omega

theorem full (n : Nat) :
    tail p δ (fun _ => 0) w n = demand w (List.range n) := by
  have low := (p.round 0).2
  have nil : p.ceiling 0 = 0 := by
    rw [Nat.zero_mul,Nat.zero_add] at low
    apply Classical.byContradiction
    intro pos
    have h := Nat.mul_le_mul_right p.latency (show 1 ≤ p.ceiling 0 by omega)
    rw [Nat.one_mul] at h
    omega
  induction n with
  | zero => simp [tail,demand]
  | succ n ih =>
    rw [tail,List.range_succ,demand_append]
    simp only [resume,nil,Nat.zero_le,if_true,ih]
    rfl

theorem packed (q n : Nat) : tail p δ (fun _ => 0) (fun _ => q) n = n*q := by
  rw [full]
  simp [demand,List.map_const',List.sum_replicate_nat]

/-- A price certificate for a release clock. Only a *missed*
    launch opportunity is charged against its wall release. -/
theorem restartBound (price : Pool) (wall : Nat → Nat) (credit : Nat)
    (missed : ∀ i k, k < p.ceiling (r i) → k*price.latency ≤ wall i*price.channels + credit)
    (n : Nat) :
    tail p δ r w n * price.latency ≤
      price.frontier wall w n + credit + max 1 δ * price.latency := by
  induction n with
  | zero => simp [tail]
  | succ i ih =>
    have goal : start p δ r w i * price.latency ≤
        max (price.frontier wall w i) (wall i*price.channels) +
          credit + max 1 δ * price.latency := by
      unfold start resume
      split
      · omega
      next late =>
        have old := missed i _ (Nat.lt_of_not_ge late)
        have last := missed i (p.ceiling (r i)-1) (by omega)
        have new := congrArg (· * price.latency)
          (show p.ceiling (r i)-1 + 1 = p.ceiling (r i) by omega)
        rw [Nat.succ_mul] at new
        have un := Nat.mul_le_mul_right price.latency (Nat.le_max_left 1 δ)
        rw [Nat.one_mul] at un
        have de := Nat.mul_le_mul_right price.latency (Nat.le_max_right 1 δ)
        split
        · rw [Nat.max_eq_left (Nat.zero_le _)]
          omega
        rw [← Nat.mul_max_mul_right,Nat.add_mul]
        omega
    rw [endAt,Nat.add_mul,frontier]
    omega

theorem regret (n : Nat) :
    tail p δ r w n * p.latency ≤ p.frontier r w n + max 1 δ * p.latency := by
  rw [← Nat.add_zero (p.frontier r w n)]
  refine restartBound p δ r w p r 0 ?_ n
  intro i k lt
  have h := Nat.mul_le_mul_right p.latency lt
  rw [Nat.succ_mul] at h
  have hr := (p.round (r i)).2
  omega

theorem causal (r' w' : Nat → Nat) {n : Nat} (same : ∀ i, i < n → r i = r' i ∧ w i = w' i) :
    tail p δ r w n = tail p δ r' w' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,b⟩ := same n (by omega)
    simp only [tail,resume,a,b,ih (fun i h => same i (by omega))]

end Booking

namespace Scale

variable {p : Pool} {g : Nat} (s : p.Scale g)

theorem released {t k : Nat} (ok : p.ceiling t ≤ k) : t ≤ s.time (k*g) := by
  apply (Nat.le_div_iff_mul_le s.positive).mpr
  have h := Nat.le_trans (p.round t).1 (Nat.mul_le_mul_right _ ok)
  simpa only [factor,Nat.mul_comm g _,Nat.mul_assoc,Nat.mul_left_comm g] using
    Nat.mul_le_mul_right g h

theorem cost (k lag : Nat) :
    s.time (k*g+lag)*p.channels ≤ k*p.latency + lag*p.latency/g := by
  have cap := Nat.div_mul_le_self ((k*g+lag)*p.latency) s.factor
  have rate : s.time (k*g+lag)*p.channels*g ≤ k*p.latency*g + lag*p.latency := by
    unfold time
    unfold factor at cap
    rw [Nat.mul_assoc _ p.channels g,Nat.mul_comm p.channels g]
    rw [Nat.mul_assoc k,Nat.mul_comm p.latency g,← Nat.mul_assoc k,← Nat.add_mul]
    exact cap
  have q := (Nat.le_div_iff_mul_le s.step).mpr rate
  rw [Nat.add_comm (k*p.latency*g),Nat.add_mul_div_right _ _ s.step,Nat.add_comm _ (k*p.latency)] at q
  exact q

end Scale
end Accelerando.Joint.Pool
