import Accelerando.Models.V3.Oracle
import Accelerando.Schedule.Herald

namespace Accelerando.V3.Anvil
open AArch64.Anvil Joint

abbrev Player (S : Type) (h : Nat) := Machine 16 S (Fin (h+1)) (Fin 2)
abbrev Expression (S : Type) (h : Nat) := Spur.Expr 16 8 (BitVec 8) S Ports (Fin (h+1))

variable {S Y : Type} {target : Record → Y} {a b h k d u v : Nat}
    {p : Player S h} {r : File S} {es : List (Op 16)}

theorem Oracle.later (h : Oracle k es d) (le : d ≤ u) : Oracle k es u := by
  obtain ⟨plan,finish,jobs,live⟩ := h
  exact ⟨plan,finish,jobs,Table.later live le⟩

theorem Arrival.oracle (h : Arrival .ports k es d) : Oracle k es d := by
  obtain ⟨plan,jobs,slots,live,_⟩ := h
  exact ⟨plan,d,⟨jobs,slots⟩,live⟩

def Forecast (p : Player S h) (r : File S) (a b k d : Nat) :=
  ∃ front : Herald Record (Expression S h) a b, ∀ x,
    front.hear x (d-4) = (compile p r).output x ∧ Oracle k (run x p r).path d

theorem separates (useful : Puncture.Recovers target)
    (gap : 2^(a+6*b)*(h+1)^14 < 256^8) (answer : S → Y)
    (ok : ∀ x, answer (run x p r).value = target x)
    (all : ∀ x, Hit (run x p r).path) (short : d ≤ 10)
    (win : Forecast p r a b k d) : False := by
  obtain ⟨front,insured⟩ := win
  obtain ⟨label,classes⟩ := front.capacity (d-4)
  let cells := ((Census.Code.bits 8).array 16).array 8
  have volume := reach useful p r answer cells.read (by
      intro i j same; simpa only [cells.right] using congrArg cells.rank same)
    (fun i => ok (cells.read i)) (fun i => all (cells.read i)) (label ∘ cells.read) (by
      intro i j same
      rw [← (insured _).1,← (insured _).1]
      exact classes _ _ same)
  have limit : 2^(a+b*(d-4))*(h+1)^14 < 256^8 := by
    have pay := Nat.mul_le_mul_left b (show d-4 ≤ 6 by omega)
    rw [Nat.mul_comm b 6] at pay
    exact Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left pay a))) gap
  exact Nat.not_le_of_gt limit
    (Nat.le_of_mul_le_mul_left volume (show 0 < Population from
      Nat.pow_pos (Nat.pow_pos (by decide))))

/-- The predictors can differ between machines. Use the shorter
    forecast, not a product of the two alphabets. -/
theorem blind (useful : Puncture.Recovers target)
    (gap : 2^(a+6*b)*(h+1)^14 < 256^8) (answer : S → Y)
    (ok : ∀ x, answer (run x p r).value = target x)
    (fast : Forecast p r a b 4 u) (other : Forecast p r a b 3 v) :
    pair u v := by
  have first := Classical.choose_spec fast
  have second := Classical.choose_spec other
  have four : 10 ≤ u := Nat.le_of_not_gt fun small =>
    separates useful gap answer ok (fun x => .inl ((first x).2.later (by omega))) (by omega) fast
  have three : 11 ≤ v := Nat.le_of_not_gt fun small =>
    separates useful gap answer ok (fun x => .inr (.inl ((second x).2.later (by omega))))
      (by omega) other
  refine ⟨four,three,?_⟩
  by_cases long : 11 ≤ u
  · exact .inl long
  exact .inr (Nat.le_of_not_gt fun small =>
    separates useful gap answer ok (fun x => .inr (.inr
      ⟨(first x).2.later (by omega),(second x).2.later (by omega)⟩)) (by omega) fast)

end Accelerando.V3.Anvil
