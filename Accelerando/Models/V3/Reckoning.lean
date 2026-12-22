import Accelerando.Models.V3.Debt

namespace Accelerando.V3.Rotor
open AArch64.Anvil

private theorem slice (xs : List Load) :
    places (xs.take 3) + places (xs.drop 3) = places xs := by
  simp only [places,← List.sum_append,← List.map_append,List.take_append_drop]

private theorem slots (xs : List Load) : xs.length ≤ places xs ∧ places xs ≤ 2 * xs.length := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons l xs ih =>
    rw [show places (l::xs) = space l.form + places xs from rfl,List.length_cons]
    cases l <;> simp only [Load.form,space] <;> omega

theorem cut {xs : List Load} (full : places xs = 14) : 1040 ≤ invoice wheel xs := by
  let second := xs.drop 3
  let third := second.drop 3
  let tail := third.drop 3
  let u := warn 0 idle xs
  let v := warn 1 idle second
  let w := warn 2 u third
  have long : 7 ≤ xs.length := by have := slots xs; omega
  have charge : invoice wheel xs = wave 0 idle xs + wave 1 idle second + wave 2 u third +
      bill 3 v w tail := by
    change bill 0 idle idle xs = _
    rw [advance,advance 1,advance 2,Nat.add_assoc,Nat.add_assoc]
  rw [charge]
  obtain ⟨first,spill,_⟩ := terms xs third (by omega)
  refine settle (b := places (second.take 3)) (d := places tail) ?_ ?_ ?_ first ?_
  · rw [Nat.add_assoc,Nat.add_assoc,slice third,slice second,slice,full]
  · have := slots (xs.take 3)
    rw [List.length_take] at this
    omega
  · intro extra
    have h := slots tail
    rw [show tail.length = third.length - 3 from List.length_drop] at h
    have len := (slots (third.take 3)).1
    rw [List.length_take] at len
    exact ⟨by omega,spill (by omega)⟩
  obtain ⟨a,b,c,e⟩ := (terms second tail (by simp [second]; omega)).2.2
  refine ⟨a,b,?_⟩
  rw [advance 3,← slice tail]
  have rest := floor (3+1) w (warn 3 v tail) (tail.drop 3)
  change 256 * _ ≤ _ at rest
  dsimp only [v] at *
  omega

theorem excess : Excess wheel :=
  fun {_} full => Nat.lt_of_lt_of_le (by decide : 1024 < 1040) (cut full)

end Accelerando.V3.Rotor
