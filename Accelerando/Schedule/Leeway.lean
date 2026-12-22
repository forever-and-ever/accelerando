import Accelerando.Schedule.Basin

namespace Accelerando.Joint.Pool

variable {p q : Pool} {r w g : Nat → Nat} {d t n extra : Nat}

/-- A later release costs fewer line equivalents at a higher price. -/
theorem compareFrontier (rate : q.latency*p.channels ≤ p.latency*q.channels)
    (r w : Nat → Nat) (n : Nat) :
    p.frontier r w n*q.latency ≤ q.frontier r w n*p.latency := by
  induction n with
  | zero => simp [frontier]
  | succ i ih =>
    have grow := Nat.mul_le_mul_left (r i) rate
    rw [frontier,frontier,Nat.add_mul,Nat.add_mul,
      ← Nat.mul_max_mul_right,← Nat.mul_max_mul_right,Nat.mul_right_comm (w i),
      Nat.mul_assoc (r i),Nat.mul_assoc (r i),Nat.mul_comm p.channels,Nat.mul_comm q.channels]
    omega

/-- Accounting in units of work, allowing the witness and its rival
    *different* costs per unit. No divisibility hypotheses on the rates. -/
abbrev Leeway (p q : Pool) (t d work extra : Nat) :=
  Margin 1 (p.latency*q.latency) ((p.channels*q.latency)*t)
    ((q.channels*p.latency)*d) work extra

theorem leeway (rate : q.latency*p.channels ≤ p.latency*q.channels)
    (upper : t*p.channels ≤ p.frontier r w n + extra*p.latency)
    (lower : q.frontier r g n ≤ d*q.channels) :
    Leeway p q t d (demand g (List.range n)) (missing w g n + extra) := by
  have hi := Nat.mul_le_mul_right q.latency upper
  have cut := Nat.mul_le_mul_right q.latency (p.erode r w g n)
  have step := compareFrontier rate r g n
  have lo := Nat.mul_le_mul_right p.latency lower
  have paid := Nat.mul_le_mul_right p.latency (q.volume r g n)
  rw [Nat.add_mul] at hi cut
  constructor
  · simpa only [Nat.mul_one,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
      Nat.le_trans paid lo
  rw [Nat.add_mul]
  simp only [Nat.mul_one,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at hi cut step lo ⊢
  omega

namespace Leeway
variable {volume : Nat}

/-- The price ratio and lost work multiply, rather than add. -/
theorem compete (ok : Leeway p q t d volume extra) {k a b c e : Nat}
    (room : k*extra ≤ volume) (rate : a*(q.channels*p.latency) ≤ b*(p.channels*q.latency))
    (fit : c*((k+1)*b) ≤ e*(k*a)) (pos : 0 < k*a) : c*t ≤ e*d := by
  have atPrice := Margin.compete ok (by decide) room
  have gap := Nat.mul_le_mul_right d rate
  have high := Nat.mul_le_mul_left (c*a) atPrice
  have mid := Nat.mul_le_mul_left (c*(k+1)) gap
  have last := Nat.mul_le_mul_right ((p.channels*q.latency)*d) fit
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos pos (Nat.mul_pos p.openLane q.delayed))
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at high mid last ⊢
  omega

theorem weighted {I : Type} (xs : List I) (mass : I → Nat) {t d g b : I → Nat}
    (h : ∀ i ∈ xs, Leeway p q (t i) (d i) (g i) (b i)) :
    Leeway p q (Accelerando.total xs mass t) (Accelerando.total xs mass d)
      (Accelerando.total xs mass g) (Accelerando.total xs mass b) := by
  have pool := Margin.weighted xs mass (t:=fun i => (p.channels*q.latency)*t i)
    (d:=fun i => (q.channels*p.latency)*d i) h
  rw [total_mul,total_mul] at pool
  exact pool

end Leeway
end Accelerando.Joint.Pool
