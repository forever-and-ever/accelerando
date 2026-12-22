import Accelerando.Results.Widen.Memory

namespace Accelerando.Widen.Slice
variable (x : Slice)

def debt (k : Nat) := k*(8*x.mode.lanes) + x.tail

def residue := 2^64+x.tail-8*x.mode.lanes

theorem extent : x.n = x.head + x.debt x.turns + 1 := by
  have h := x.layout
  rw [Nat.add_mul,Nat.mul_comm 8 x.turns,Nat.mul_assoc] at h
  have := x.pos
  unfold debt tail
  omega

theorem inRange : x.n < 2^64 := by have := x.room; have := x.length; omega

theorem left : x.head ≤ x.n := by have := x.extent; omega

theorem piece : x.tail < 8*x.mode.lanes := by
  have h := Nat.mul_le_mul_right x.mode.lanes x.small
  rw [Nat.succ_mul] at h
  have := x.pos
  unfold tail
  omega

theorem debt_step (k : Nat) : x.debt (k+1) = x.debt k + 8*x.mode.lanes := by
  simp [debt,Nat.succ_mul,Nat.add_right_comm]

theorem bias : (x.n-x.head) - (8*x.mode.lanes+1) = x.debt (x.turns-1) ∧
    8*x.mode.lanes+1 ≤ x.n-x.head := by
  have h := x.extent
  have step := x.debt_step (x.turns-1)
  rw [show x.turns-1+1 = x.turns by have := x.full; omega] at step
  omega

theorem low : x.debt (x.turns-1) % x.mode.lanes + 1 = x.last := by
  have h := x.pos
  have last : (x.last-1)%x.mode.lanes = x.last-1 := Nat.mod_eq_of_lt (by omega)
  unfold debt tail
  rw [← Nat.mul_assoc]
  simpa [last] using (show x.last-1+1=x.last by omega)

theorem testBit (k : Nat) (small : k < 3) :
    (x.residue / 2^(4-x.mode.b+k) % 2 = 0) ↔ ¬ picked x.rest k := by
  have h := x.pos
  have l := x.small
  unfold residue tail picked
  generalize x.mode = m at *
  obtain ⟨sz,sign⟩ := m
  have cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases cases with rfl|rfl|rfl <;> cases sz <;>
    simp [Mode.lanes,Mode.b] at h ⊢ <;> omega

theorem cursor (i k : Nat) : x.output i%16 = 0 → x.output (i+k*x.mode.lanes)%16 = 0 := by
  intro h
  rw [x.output_group]
  omega

end Accelerando.Widen.Slice
