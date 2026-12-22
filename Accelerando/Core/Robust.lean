import Accelerando.Core.Invoice

namespace Accelerando

/-- Every rational workload mix in which the heaviest row has at
    most hi/lo times the mass of the lightest. Use 0:1 for all mixes. -/
def Robust {I : Type} (xs : List I) (a b : I → Nat) (p q lo hi : Nat) :=
  ∀ w : I → Nat, (∀ i ∈ xs, ∀ j ∈ xs, lo*w i ≤ hi*w j) →
    p*total xs w a ≤ q*total xs w b

namespace Robust
variable {I : Type} (xs : List I) (a b : I → Nat) (p q : Nat) {lo hi : Nat}

def loss (i : I) := p*a i - q*b i
def gain (i : I) := q*b i - p*a i

private theorem trade (w : I → Nat) :
    p*total xs w a ≤ q*total xs w b ↔
    total xs w (loss a b p q) ≤ total xs w (gain a b p q) := by
  have restore : (fun i => p*a i+gain a b p q i) = (fun i => q*b i+loss a b p q i) := by
    funext i; unfold gain loss; omega
  have h := congrArg (total xs w) restore
  rw [total_add,total_add,total_mul,total_mul] at h
  omega

/-- The maximizer pays high mass on every loss and low on every
    gain. This tests a ratio of sums, not a mean of local ratios. -/
theorem exact (order : lo ≤ hi) (pos : 0 < hi) :
    Robust xs a b p q lo hi ↔
      hi*demand (loss a b p q) xs ≤ lo*demand (gain a b p q) xs := by
  let l := loss a b p q
  let g := gain a b p q
  constructor
  · intro safe
    let w := fun i => if q*b i < p*a i then hi else lo
    have bounded (i : I) : lo ≤ w i ∧ w i ≤ hi := by unfold w; split <;> omega
    have h := (trade xs a b p q w).mp (safe w fun i _ j _ =>
      Nat.le_trans (Nat.mul_le_mul_left lo (bounded i).2)
        (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (bounded j).1))
    have charge : (fun i => w i*l i) = (fun i => hi*l i) := by
      funext i; unfold w; split
      · rfl
      next le => rw [show l i = 0 by unfold l loss; omega]; simp
    have rebate : (fun i => w i*g i) = (fun i => lo*g i) := by
      funext i; unfold w; split
      · rw [show g i = 0 by unfold g gain; omega]; simp
      rfl
    change demand (fun i => w i*l i) xs ≤ demand (fun i => w i*g i) xs at h
    rw [charge,rebate,demand_mul,demand_mul] at h
    exact h
  intro limit w range
  apply (trade xs a b p q w).mpr
  by_cases nil : xs = []
  · simp [nil,total,demand]
  obtain ⟨i,mem,one⟩ := List.mem_map.mp (List.max_mem (l:=xs.map w) (by simp [nil]))
  have peak (j : I) (h : j ∈ xs) : w j ≤ w i := by
    rw [one]
    exact List.le_max_of_mem (List.mem_map.mpr ⟨j,h,rfl⟩)
  have top : total xs w l ≤ w i*demand l xs := by
    rw [← demand_mul]
    exact demand_mono fun j hj => Nat.mul_le_mul_right _ (peak j hj)
  have bottom : w i*(lo*demand g xs) ≤ hi*total xs w g := by
    rw [← Nat.mul_assoc,Nat.mul_comm (w i),← demand_mul,total,← demand_mul]
    exact demand_mono fun j hj => by
      rw [← Nat.mul_assoc hi]; exact Nat.mul_le_mul_right _ (range i mem j hj)
  apply Nat.le_of_mul_le_mul_left _ pos
  apply Nat.le_trans (Nat.mul_le_mul_left _ top)
  rw [Nat.mul_left_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ limit) bottom

/-- Put conservative bills in the test, then apply its result to
    any actual deadlines covered by those bills. -/
theorem covered {t d : I → Nat} {unit : Nat} (positive : 0 < unit)
    (h : ∀ i ∈ xs, Invoice unit (t i) (d i) (a i) (b i))
    (safe : Robust xs a b p q lo hi) : Robust xs t d p q lo hi :=
  fun w good => (Invoice.weighted xs w h).compete positive (safe w good)

end Robust
end Accelerando
