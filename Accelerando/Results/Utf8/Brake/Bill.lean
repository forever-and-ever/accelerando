import Accelerando.Results.Utf8.Brake.Docket
import Accelerando.Results.Utf8.Dual.Demand

namespace Accelerando.Utf8.Brake
open Joint
open Dual (pairs fork slot x y)

variable (z : Pitch) {q i j k t : Nat}

/-- Initial requests plus pairs, minus duplicates at the split. -/
def hinted (q k : Nat) :=
  2*z.lead+2 + 2*k - min (58+2*pairs q-q) (k+z.lead+2-fork q)

def charge (q k : Nat) := if k < pairs q then hinted z q k else q
def consumed (q k : Nat) := if k < pairs q then 0 else q

theorem amount (big : 512 ≤ q) (fits : k ≤ pairs q) :
    2*k+2*z.lead ≤ hinted z q k ∧ hinted z q k ≤ 2*k+2*z.lead+2 ∧
    2*z.lead+2 ≤ hinted z q k ∧ hinted z q k ≤ q := by
  have := Dual.split big
  have := z.bounds
  unfold hinted; omega

theorem full (_big : 512 ≤ q) : charge z q (pairs q) = q := by
  simp [charge]

theorem size (big : 512 ≤ q) (fits : k ≤ pairs q) :
    2*k+2*z.lead ≤ charge z q k ∧ charge z q k ≤ 2*k+58 ∧
    2*z.lead+2 ≤ charge z q k ∧ charge z q k ≤ q := by
  have := amount z big fits
  have := Dual.split big
  have := z.bounds
  unfold charge; split <;> omega

theorem covered (big : 512 ≤ q) (fits : k ≤ pairs q) : hinted z q k ≤ charge z q k := by
  have := amount z big fits
  unfold charge; split <;> omega

theorem grows (big : 512 ≤ q) (fits : k ≤ pairs q) (le : i ≤ k) :
    charge z q i ≤ charge z q k := by
  have := covered z big fits
  by_cases lt : i < pairs q
  · rw [charge,if_pos lt]
    apply Nat.le_trans _ this
    unfold hinted; omega
  rw [show i=k by omega]
  exact Nat.le_refl _

/-- A repeated left request never creates a gap in the right stream. -/
theorem step (big : 512 ≤ q) (under : i < pairs q) :
    slot q (y q i z)+1 = hinted z q (i+1) ∧
    ((slot q (x q i z) < 2*z.lead+2 ∧ slot q (y q i z) = hinted z q i) ∨
     (slot q (x q i z) = hinted z q i ∧ slot q (y q i z) = hinted z q i+1)) := by
  have := Dual.split big
  have := z.bounds
  by_cases late : i+z.lead < pairs q
  all_goals
    simp only [x,y,late,if_true,if_false]
    unfold hinted slot; dsimp only; (repeat' split) <;> omega

theorem announced (big : 512 ≤ q) (fits : k ≤ pairs q) (long : 2*z.lead+2 ≤ j)
    (active : j < hinted z q k) :
    ∃ i, i < k ∧ hinted z q i ≤ j ∧ (slot q (x q i z) = j ∨ slot q (y q i z) = j) := by
  induction k with
  | zero => have := amount z big fits; omega
  | succ k ih =>
    by_cases old : j < hinted z q k
    · obtain ⟨i,h,rest⟩ := ih (by omega) old
      exact ⟨i,by omega,rest⟩
    have := step z (i:=k) big fits
    exact ⟨k,by omega,by omega,by omega⟩

theorem hinted_grows (le : i ≤ k) : hinted z q i ≤ hinted z q k := by
  unfold hinted; omega

theorem member {v : Probe Nat} (under : i < k) (event : (v,t) ∈ ports z q i) :
    (v,46+15*i+t) ∈ pending z q k := by
  refine List.mem_append_right _ (Station.event.mpr ⟨i,Nat.zero_le _,by omega,?_⟩)
  exact List.mem_map.mpr ⟨_,event,rfl⟩

end Accelerando.Utf8.Brake
