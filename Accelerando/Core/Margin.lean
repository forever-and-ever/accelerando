import Accelerando.Core.Demand

namespace Accelerando
variable {I : Type}

def total (xs : List I) (weight price : I → Nat) :=
  demand (fun x => weight x * price x) xs

theorem total_mul (xs : List I) (mass : I → Nat) (c : Nat) (v : I → Nat) :
    total xs mass (fun i => c*v i) = c*total xs mass v := by
  unfold total
  rw [← demand_mul]
  exact congrArg (fun f => demand f xs) (funext fun i => Nat.mul_left_comm ..)

theorem total_add (xs : List I) (mass v z : I → Nat) :
    total xs mass (fun i => v i + z i) = total xs mass v + total xs mass z := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    simp only [total,demand,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
    omega

/-- Requiring a weak win for every finite rational prior is exactly
    requiring it on each input, including singletons. -/
theorem everyPrior {a b : I → Nat} :
    (∀ xs w, total xs w a ≤ total xs w b) ↔ ∀ x, a x ≤ b x := by
  constructor
  · intro all x
    simpa [total,demand] using all [x] (fun _ => 1)
  intro h xs w
  exact demand_mono fun i _ => Nat.mul_le_mul_left _ (h i)

/-- Additive slack against a rival, with a matching lower bound on
    the rival's work. Units need not be ticks. -/
structure Margin (scale rate t rival work slack : Nat) : Prop where
  floor : work * rate ≤ rival * scale
  cost : t * scale ≤ rival * scale + slack * rate

namespace Margin
variable {scale rate t d w a k : Nat}

/-- Approximation follows from a *single* budget on total slack. -/
theorem compete (h : Margin scale rate t d w a) (pos : 0 < scale) (room : k*a ≤ w) :
    k*t ≤ (k+1)*d := by
  have paid := Nat.mul_le_mul_left k h.cost
  have enough := Nat.le_trans (Nat.mul_le_mul_right rate room) h.floor
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_add,← Nat.mul_assoc k a rate] at paid
  rw [Nat.mul_assoc,Nat.succ_mul,Nat.add_mul,Nat.mul_assoc]
  omega

theorem weighted (xs : List I) (weight : I → Nat) {t d w a : I → Nat}
    (h : ∀ i ∈ xs, Margin scale rate (t i) (d i) (w i) (a i)) :
    Margin scale rate (total xs weight t) (total xs weight d)
      (total xs weight w) (total xs weight a) := by
  induction xs with
  | nil => simp [total,demand]; constructor <;> simp
  | cons i xs ih =>
    rw [List.forall_mem_cons] at h
    have u := ih h.2
    have lo := Nat.mul_le_mul_left (weight i) h.1.floor
    have hi := Nat.mul_le_mul_left (weight i) h.1.cost
    have split (f : I → Nat) :
        total (i::xs) weight f = weight i*f i + total xs weight f := rfl
    have := u.floor
    have := u.cost
    rw [Nat.mul_add] at hi
    constructor <;> simp only [split,Nat.add_mul,Nat.mul_assoc] <;> omega

end Margin
end Accelerando
