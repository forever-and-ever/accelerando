import Accelerando.Schedule.Backlog
import Accelerando.Core.Demand

namespace Accelerando.Joint

/-- Return to the empty machine before accepting the next call. -/
def serial (release duration : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => max (serial release duration i) (release i) + duration i

namespace Pool

variable (p : Pool) (r w : Nat → Nat) {t : Nat → Nat} {n d extra k : Nat}

theorem volume (n : Nat) :
    demand w (List.range n) * p.latency ≤ p.frontier r w n := by
  induction n with
  | zero => simp [demand, frontier]
  | succ n ih =>
    rw [List.range_succ,demand_append,Nat.add_mul,frontier]
    exact Nat.add_le_add_right (Nat.le_trans ih (Nat.le_max_left ..)) _

/-- Serial composition pays each drain in full. No assumption on
    where the critical release falls. -/
theorem drains (one : ∀ i, i < n → t i*p.channels ≤ w i*p.latency + extra) :
    serial r t n*p.channels ≤ p.frontier r w n + n*extra := by
  induction n with
  | zero => simp [serial,frontier]
  | succ i ih =>
    have prior := ih fun j hj => one j (by omega)
    have next := one i (by omega)
    rw [serial,frontier,Nat.add_mul,Nat.succ_mul]
    rcases Nat.le_total (serial r t i) (r i) with idle|busy
    · rw [Nat.max_eq_right idle]
      omega
    rw [Nat.max_eq_left busy]
    omega

theorem margin (one : ∀ i, i < n → t i*p.channels ≤ w i*p.latency + extra)
    (lower : p.frontier r w n ≤ d*p.channels)
    (enough : k*(n*extra) ≤ demand w (List.range n)*p.latency) :
    k*serial r t n ≤ (k+1)*d := by
  have upper := Nat.mul_le_mul_left k (p.drains r w one)
  rw [Nat.mul_add] at upper
  have slack := Nat.le_trans enough (Nat.le_trans (p.volume r w n) lower)
  have hard := Nat.mul_le_mul_left k lower
  apply Nat.le_of_mul_le_mul_right _ p.openLane
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.succ_mul]
  omega

end Pool
end Accelerando.Joint
