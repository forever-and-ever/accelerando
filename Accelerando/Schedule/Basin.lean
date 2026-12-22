import Accelerando.Core.Margin
import Accelerando.Schedule.Serial

namespace Accelerando.Joint.Pool

variable (p : Pool) (r w g : Nat → Nat) {d t n lag stride count : Nat}

def missing (w g : Nat → Nat) (n : Nat) :=
  demand (fun i => w i - g i) (List.range n)

/-- Deleting work anywhere, even before the critical suffix, can
    advance the frontier by at most the volume deleted. -/
theorem erode (n : Nat) :
    p.frontier r w n ≤ p.frontier r g n + missing w g n*p.latency := by
  induction n with
  | zero => simp [frontier]
  | succ n ih =>
    have next := Nat.mul_le_mul_right p.latency
      (show w n ≤ g n + (w n - g n) by omega)
    rw [Nat.add_mul] at next
    have add : missing w g (n+1) = missing w g n + (w n - g n) := by
      rw [missing,List.range_succ,demand_append]
      rfl
    rw [frontier,frontier,add,Nat.add_mul]
    omega

theorem basin
    (upper : t*p.channels ≤ p.frontier r w n + count * (lag*p.latency/stride))
    (lower : p.frontier r g n ≤ d*p.channels) :
    Margin (stride*p.channels) p.latency t d (stride*demand g (List.range n))
      (stride*missing w g n + lag*count) := by
  have round := Nat.mul_le_mul_left count (Nat.div_mul_le_self (lag*p.latency) stride)
  have floor := Nat.mul_le_mul_left stride (Nat.le_trans (p.volume r g n) lower)
  have high := Nat.mul_le_mul_left stride upper
  have low := Nat.mul_le_mul_left stride (p.erode r w g n)
  have hard := Nat.mul_le_mul_left stride lower
  constructor
  · simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using floor
  simp only [Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm]
    at round high low hard ⊢
  omega

end Accelerando.Joint.Pool
