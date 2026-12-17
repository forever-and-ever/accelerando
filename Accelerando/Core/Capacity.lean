import Std

namespace Accelerando

variable {Event : Type}

def demand (charge : Event → Nat) (trace : List Event) : Nat :=
  (trace.map charge).sum

/-- The capacity is in charged transfers per cycle. It is a property of
    a price function, not a hardware axiom. -/
def Capacity (charge : Event → Nat) (price : List Event → Nat) (rate : Nat) : Prop :=
  ∀ trace, demand charge trace ≤ rate * price trace

/-- A resource serving r units per cycle needs this many whole cycles. -/
def pressure (units rate : Nat) := (units + rate - 1) / rate

theorem supplied {units rate : Nat} (positive : 0 < rate) :
    units ≤ rate * pressure units rate := by
  have h := Nat.mod_add_div (units + rate - 1) rate
  have rem := Nat.mod_lt (units + rate - 1) positive
  unfold pressure
  omega

/-- From mandatory work, in any unit, to a rounded cycle floor. -/
theorem Capacity.floor {charge : Event → Nat} {price : List Event → Nat}
    {width rate units : Nat} {trace : List Event} (law : Capacity charge price rate)
    (positive : 0 < width * rate) (work : units ≤ width * demand charge trace) :
    pressure units (width * rate) ≤ price trace := by
  have bound := Nat.le_trans work (Nat.mul_le_mul_left width (law trace))
  unfold pressure
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul positive, Nat.succ_mul, Nat.mul_comm (price trace), Nat.mul_assoc]
  omega

theorem demand_fold {State : Type} (step : State → Event → State)
    (count : State → Nat) (charge : Event → Nat)
    (adds : ∀ s e, count (step s e) = count s + charge e)
    (trace : List Event) (start : State) :
    count (trace.foldl step start) = count start + demand charge trace := by
  induction trace generalizing start with
  | nil => simp [demand]
  | cons hd tl ih => rw [List.foldl_cons, ih, adds]; simp [demand, Nat.add_assoc]

end Accelerando
