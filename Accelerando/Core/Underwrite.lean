import Accelerando.Core.Margin

namespace Accelerando.Underwrite

/-- A nonnegative price separates the region of allowed mixtures
    from every mixture violating the target cost ratio. -/
theorem insure {I : Type} (rows : List I) (mass a r g b : I → Nat) (p q z : Nat)
    (dual : ∀ i ∈ rows, p*a i + z*g i ≤ q*r i + z*b i)
    (cover : total rows mass b ≤ total rows mass g) :
    p*total rows mass a ≤ q*total rows mass r := by
  have all : total rows mass (fun i => p*a i + z*g i) ≤
      total rows mass (fun i => q*r i + z*b i) :=
    demand_mono fun i hi => Nat.mul_le_mul_left (mass i) (dual i hi)
  rw [total_add rows mass (fun i => p*a i) (fun i => z*g i),
    total_add rows mass (fun i => q*r i) (fun i => z*b i),
    total_mul,total_mul,total_mul,total_mul] at all
  have := Nat.mul_le_mul_left z cover
  omega

structure Row where
  ours : Nat
  rival : Nat
  credit : Nat
  exposure : Nat

def Guarantee (xs : List Row) (p q : Nat) :=
  ∀ mass, total xs mass Row.exposure ≤ total xs mass Row.credit →
    p*total xs mass Row.ours ≤ q*total xs mass Row.rival

theorem certify (rows : List Row) (p q z : Nat)
    (paid : rows.all fun i => decide (p*i.ours + z*i.credit ≤ q*i.rival + z*i.exposure)) :
    Guarantee rows p q :=
  fun mass => insure rows mass _ _ _ _ p q z
    (fun _ mem => of_decide_eq_true (List.all_eq_true.mp paid _ mem))

end Accelerando.Underwrite
