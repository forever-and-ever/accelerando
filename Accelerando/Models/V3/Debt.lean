import Accelerando.Models.V3.Bill

namespace Accelerando.V3.Rotor
open AArch64.Anvil

/-- The only cross-wave term needed in the linear certificate. Prices
    here retain their factor of sixteen. -/
def Echo (a c x z : Nat) :=
  4 ≤ a → c = 3 → 128*a ≤ x + z + 80

def Even (a c x z : Nat) :=
  16*a ≤ x ∧ 128*a ≤ x + 400 ∧
  64*c ≤ z ∧ (4 ≤ c → 128*c ≤ z + 64)

def Odd (b d y w : Nat) :=
  32*b ≤ y ∧ 256*b ≤ y + 800 ∧
  128*d ≤ w ∧ (4 ≤ d → 128*d + 128 ≤ w)

/-- Agnostic to rank order, pair assignments, the number of phases,
    the replay implementation, and any particular witness. -/
theorem settle {a b c d x y z w : Nat}
    (sum : a + b + c + d = 14) (capacity : a ≤ 6)
    (more : 0 < d → 3 ≤ c ∧ Echo a c x z)
    (even : Even a c x z) (odd : Odd b d y w) :
    1040 ≤ x + y + z + w := by
  unfold Even at even
  unfold Odd at odd
  unfold Echo at more
  omega

private def layers : Nat → List (List Load)
  | 0 => [[]]
  | n+1 => [] :: (layers n).flatMap (fun t => [.single::t, .pair::t, .wide::t])

private theorem listed {n : Nat} {xs : List Load} (le : xs.length ≤ n) : xs ∈ layers n := by
  induction n generalizing xs with
  | zero =>
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero le)]
    exact List.mem_cons_self
  | succ n ih =>
    cases xs with
    | nil => exact List.mem_cons_self
    | cons x xs =>
      apply List.mem_cons_of_mem
      refine List.mem_flatMap.mpr ⟨xs,ih (Nat.le_of_succ_le_succ le),?_⟩
      cases x <;> simp

private def localLaw (earlier later : List Load) :=
  let a := places earlier
  let c := places later
  let x := wave 0 idle earlier
  let z := wave 2 (warn 0 idle earlier) later
  Even a c x z ∧ (3 ≤ later.length → Echo a c x z) ∧
    Odd a c (wave 1 idle earlier) (wave 3 (warn 1 idle earlier) later)

private instance (xs ys : List Load) : Decidable (localLaw xs ys) := by
  unfold localLaw Even Echo Odd; infer_instance

private def test :=
  ((layers 3).filter fun xs => xs.length == 3).all fun xs =>
    (layers 3).all fun ys => decide (localLaw xs ys)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem tests : test := by decide +kernel

private theorem localTerms (xs ys : List Load) (len : 3 ≤ xs.length) :
    localLaw (xs.take 3) (ys.take 3) := by
  apply of_decide_eq_true
  have l : (xs.take 3).length = 3 := by simp [Nat.min_eq_left len]
  exact List.all_eq_true.mp (List.all_eq_true.mp tests _ (List.mem_filter.mpr
    ⟨listed (Nat.le_of_eq l),beq_iff_eq.mpr l⟩)) _ (listed (by rw [List.length_take]; exact Nat.min_le_left _ _))

theorem terms (xs ys : List Load) (len : 3 ≤ xs.length) :
    Even (places (xs.take 3)) (places (ys.take 3))
      (wave 0 idle xs) (wave 2 (warn 0 idle xs) ys) ∧
    (3 ≤ ys.length → Echo (places (xs.take 3)) (places (ys.take 3))
      (wave 0 idle xs) (wave 2 (warn 0 idle xs) ys)) ∧
    Odd (places (xs.take 3)) (places (ys.take 3))
      (wave 1 idle xs) (wave 3 (warn 1 idle xs) ys) := by
  have early (t) : warn t idle (xs.take 3) = warn t idle xs := by
    match xs with
    | [] | [_] | [_,_] | _::_::_::_ => rfl
  simpa only [localLaw,wave,List.length_take,Nat.le_min,Nat.le_refl,true_and,
    List.take_take,Nat.min_self,early] using localTerms xs ys len

end Accelerando.V3.Rotor
