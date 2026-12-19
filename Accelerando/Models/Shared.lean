import Accelerando.Models.Resource

namespace Accelerando

/-- Loads and stores, or any two demands, sharing a finite supply.
    Round once, after combining the demands. -/
structure Shared (E : Type) where
  first : E → Nat
  second : E → Nat
  a : Nat
  b : Nat
  rate : Nat
  positive : 0 < rate := by decide

namespace Shared
variable {E : Type}

def row (s : Shared E) : Resource E :=
  ⟨fun e => s.a * s.first e + s.b * s.second e, s.rate, s.positive⟩

def floor (s : Shared E) (x y : Nat) := pressure (s.a * x + s.b * y) s.rate

theorem exactDemand (s : Shared E) (trace : List E) :
    demand s.row.units trace =
      s.a * demand s.first trace + s.b * demand s.second trace := by
  induction trace with
  | nil => simp [demand]
  | cons h t ih =>
    simp only [demand, row, List.map_cons, List.sum_cons, Nat.mul_add] at *
    rw [ih]
    omega

/-- Two independent work obligations must hold on the very same execution. -/
theorem bound (s : Shared E) {trace : List E} {x y price : Nat}
    (supply : s.row.cycles trace ≤ price)
    (left : x ≤ demand s.first trace) (right : y ≤ demand s.second trace) :
    s.floor x y ≤ price := by
  apply Nat.le_trans _ supply
  unfold Resource.cycles
  rw [s.exactDemand]
  exact Nat.div_le_div_right (Nat.sub_le_sub_right
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left s.a left)
      (Nat.mul_le_mul_left s.b right)) (Nat.le_refl s.rate)) 1)

end Shared
end Accelerando
