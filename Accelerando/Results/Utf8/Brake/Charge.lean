import Accelerando.Results.Utf8.Brake.Docket
import Accelerando.Results.Utf8.Dual.Demand

namespace Accelerando.Utf8.Brake
open Joint Zen2.Weir
open Dual (pairs fork slot x y wall stretch)

variable {q i j k t : Nat}

def charge (q k : Nat) := 58 + 2*k - min (58+2*pairs q-q) (k+30-fork q)
def consumed (q k : Nat) := if k < pairs q then 0 else q

theorem size (big : 512 ≤ q) (fits : k ≤ pairs q) :
    2*k+56 ≤ charge q k ∧ charge q k ≤ 2*k+58 ∧
    58 ≤ charge q k ∧ charge q k ≤ q := by
  have := Dual.split big
  unfold charge; omega

theorem full (big : 512 ≤ q) : charge q (pairs q) = q := by
  have := Dual.split big
  unfold charge; omega

theorem grows (le : i ≤ k) : charge q i ≤ charge q k := by
  unfold charge; omega

/-- The left hint repeats one of the initial requests at the seam.
    The right hint still advances the acquisition frontier exactly. -/
theorem step (big : 512 ≤ q) (under : i < pairs q) :
    slot q (y q i)+1 = charge q (i+1) ∧
    ((slot q (x q i) < 58 ∧ slot q (y q i) = charge q i) ∨
     (slot q (x q i) = charge q i ∧ slot q (y q i) = charge q i+1)) := by
  have := Dual.split big
  by_cases late : i+28 < pairs q
  all_goals
    simp only [x,y,late,if_true,if_false]
    unfold charge slot; dsimp only; (repeat' split) <;> omega

private theorem announced (big : 512 ≤ q) (fits : k ≤ pairs q) (long : 58 ≤ j)
    (active : j < charge q k) :
    ∃ i, i < k ∧ 2*i+56 ≤ j ∧ (slot q (x q i) = j ∨ slot q (y q i) = j) := by
  induction k with
  | zero => have := size big fits; omega
  | succ k ih =>
    by_cases old : j < charge q k
    · obtain ⟨i,h,rest⟩ := ih (by omega) old
      exact ⟨i,by omega,rest⟩
    have := size (k:=k) big (by omega)
    have := step (i:=k) big fits
    exact ⟨k,by omega,by omega,by omega⟩

def sheet (q k : Nat) : Score Reg Port where
  tile := strip q k
  io := docket q k
  clock := (Dual.sheet (charge q k)).clock
  span := span q k
  age := 15

theorem over (big : 512 ≤ q) (fits : k ≤ pairs q) :
    wall (charge q k) (span q k) ≤ charge q k*8+416 := by
  rw [span]
  split
  · have := size big fits
    unfold wall stretch; (repeat' split) <;> omega
  rw [show k = pairs q by omega,full big]
  exact Dual.covered big

theorem member {v : Probe Nat} (under : i < k) (event : (v,t) ∈ ports q i) :
    (v,46+15*i+t) ∈ docket q k := by
  refine List.mem_append_left _ (List.mem_append_right _ (Station.event.mpr
    ⟨i,Nat.zero_le _,by omega,?_⟩))
  exact List.mem_map.mpr ⟨_,event,rfl⟩

private theorem early (big : 512 ≤ q) (fits : k ≤ pairs q) (lt : i < k)
    (time : t ≤ 8) (lead : 2*i+56 ≤ j) :
    wall (charge q k) (46+15*i+t) < 8+j*8 := by
  have := size big fits
  unfold wall stretch; (repeat' split) <;> omega

theorem issued (big : 512 ≤ q) (fits : k ≤ pairs q) (active : j < charge q k) :
    ∃ t, (.request j,t) ∈ docket q k ∧ wall (charge q k) t < 8+j*8 := by
  by_cases short : j < 58
  · obtain ⟨t,r,mem,lt⟩ := Dual.warmup j (List.mem_range.mpr short)
    refine ⟨t,List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ mem)),?_⟩
    rw [wall,if_pos (List.mem_range.mp r)]
    exact lt
  obtain ⟨i,under,long,here⟩ := announced big fits (by omega) active
  rcases here with xside|yside
  · have mem : (Probe.request j,5) ∈ ports q i := by simp [ports,probes,xside]
    exact ⟨_,member under mem,early big fits under (by decide) long⟩
  have mem : (Probe.request j,8) ∈ ports q i := by simp [ports,probes,yside]
  exact ⟨_,member under mem,early big fits under (by decide) long⟩

end Accelerando.Utf8.Brake
