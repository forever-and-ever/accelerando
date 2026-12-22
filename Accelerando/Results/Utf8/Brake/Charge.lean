import Accelerando.Results.Utf8.Brake.Clock

namespace Accelerando.Utf8.Brake
open Joint
open Dual (pairs slot x y)

variable (z : Pitch) {q j k : Nat}

set_option maxRecDepth 8192 in
theorem warmup : ∀ j ∈ List.range (2*z.lead+2),
    ∃ t ∈ List.range 24, (Probe.request j,t) ∈ Dual.announced z ∧ t < 8+j*8 := by
  cases z <;> decide +kernel

/-- The short prologue omits the last launches. Every one must
    be authorized in time by the shared 24-ahead tail itself. -/
private theorem fromTail (big : 512 ≤ q)
    (long : hinted z q (pairs q) ≤ j) (live : j < q) :
    ∃ t, (.request j,t) ∈ Dual.outflow q ∧ wall z q (pairs q) t < 8+j*8 := by
  have := Dual.split big
  have := z.bounds
  have := z.fit
  have := amount z (k:=pairs q) big (Nat.le_refl _)
  unfold hinted at long
  have inside : q-56 ≤ j-24 ∧ j-24 < q := by omega
  let i := j-24
  refine ⟨Dual.secondPhase q i+2,List.mem_append_left _ (Station.event.mpr
    ⟨i,inside.1,by unfold i; omega,?_⟩),?_⟩
  · apply List.mem_map.mpr
    have target : Motif.target q i = j := by unfold Motif.target i; split <;> omega
    exact ⟨(.request j,2),by simp [Motif.row,Motif.next,target],rfl⟩
  apply inTime z (show j < charge z q (pairs q) by rw [full z big]; exact live)
  unfold stretch Dual.secondPhase i
  omega

theorem prompt {n : Nat} (big : 512 ≤ q) (fits : k ≤ pairs q) (bound : j < hinted z q k)
    (active : j < n) :
    ∃ t, (.request j,t) ∈ pending z q k ∧ gauge z q n t < 8+j*8 := by
  by_cases short : j < 2*z.lead+2
  · obtain ⟨t,r,mem,lt⟩ := warmup z j (List.mem_range.mpr short)
    refine ⟨t,List.mem_append_left _ (List.mem_append_left _ mem),?_⟩
    rw [gauge,if_pos (List.mem_range.mp r)]
    exact lt
  obtain ⟨i,under,long,here⟩ := announced z big fits (by omega) bound
  rcases here with xside|yside
  · have mem : (Probe.request j,5) ∈ ports z q i := by simp [ports,probes,xside]
    exact ⟨_,member z under mem,early z big fits under (by decide) long active⟩
  have mem : (Probe.request j,8) ∈ ports z q i := by simp [ports,probes,yside]
  exact ⟨_,member z under mem,early z big fits under (by decide) long active⟩

theorem issued (big : 512 ≤ q) (fits : k ≤ pairs q) (active : j < charge z q k) :
    ∃ t, (.request j,t) ∈ docket z q k ∧ wall z q k t < 8+j*8 := by
  by_cases bound : j < hinted z q k
  · obtain ⟨t,mem,lt⟩ := prompt z big fits bound active
    exact ⟨t,List.mem_append_left _ mem,lt⟩
  have eq : k = pairs q := by unfold charge at active; split at active <;> omega
  subst k
  rw [full z big] at active
  obtain ⟨t,mem,lt⟩ := fromTail z big (by omega) active
  exact ⟨_,List.mem_append_right _ (by simpa [suffix] using mem),lt⟩

end Accelerando.Utf8.Brake
