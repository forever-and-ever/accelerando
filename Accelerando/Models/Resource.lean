import Accelerando.Core.Capacity

namespace Accelerando

/-- A scaled resource row. For example 10 units per operation and
    33 units per cycle represent 3.3 operations per cycle exactly. -/
structure Resource (E : Type) where
  units : E → Nat
  rate : Nat
  positive : 0 < rate := by decide

namespace Resource
variable {E : Type}

def cycles (r : Resource E) (trace : List E) :=
  pressure (demand r.units trace) r.rate

theorem capacity (r : Resource E) : Capacity r.units r.cycles r.rate :=
  fun _ => supplied r.positive

def bottleneck (rows : List (Resource E)) (trace : List E) (base : Nat := 0) :=
  rows.foldr (fun r cost => max (r.cycles trace) cost) base

theorem dominates {r : Resource E} {rows : List (Resource E)} (mem : r ∈ rows)
    (trace : List E) (base : Nat) : r.cycles trace ≤ bottleneck rows trace base := by
  induction rows with
  | nil => contradiction
  | cons h t ih =>
    rcases List.mem_cons.mp mem with eq | inside
    · subst r; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih inside) (Nat.le_max_right _ _)

/-- One transfer consumes at least scale units. Other demands can
    compete for that service without invalidating the bound. -/
theorem unscale {r : Resource E} {price : List E → Nat}
    (dominatesRow : ∀ t, r.cycles t ≤ price t)
    {charge : E → Nat} {scale rate : Nat} (pos : 0 < scale)
    (cost : ∀ e, scale * charge e ≤ r.units e) (supply : r.rate ≤ scale * rate) :
    Capacity charge price rate := by
  intro t
  have counted : scale * demand charge t ≤ demand r.units t := by
    induction t with
    | nil => simp [demand]
    | cons e es ih =>
      simp only [demand, List.map_cons, List.sum_cons, Nat.mul_add] at *
      exact Nat.add_le_add (cost e) ih
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc]
  exact Nat.le_trans counted <| Nat.le_trans (r.capacity t) <| Nat.mul_le_mul supply (dominatesRow t)

end Resource
end Accelerando
