import Accelerando.Results.Utf8.Dual.Clock

namespace Accelerando.Utf8.Dual
open Joint

variable {q i j t : Nat}

theorem atPair {v : Probe Nat} (under : i < pairs q) (event : (v,t) ∈ ports q i) :
    (v,46+15*i+t) ∈ docket q := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (Station.event.mpr ⟨i,Nat.zero_le _,by omega,?_⟩)))
  exact List.mem_map.mpr ⟨_,event,rfl⟩

private theorem lookahead (big : 512 ≤ q) (long : 58 ≤ j) (valid : j < q) :
    ∃ i, i < pairs q ∧ 2*i+56 ≤ j ∧ (slot q (x q i) = j ∨ slot q (y q i) = j) := by
  have := Dual.split big
  by_cases last : q-56 ≤ j
  · let i := pairs q-28+(j-(q-56))/2
    have tail : ¬ i+28 < pairs q := by unfold i; omega
    refine ⟨i,by unfold i; omega,by unfold i; omega,?_⟩
    change slot q (if i+28 < pairs q then i+29 else q-56+2*(i+28-pairs q)) = j ∨
      slot q (if i+28 < pairs q then fork q+i+28 else q-56+2*(i+28-pairs q)+1) = j
    rw [if_neg tail,if_neg tail,outside big (by omega),outside big (by omega)]
    unfold i; omega
  obtain ⟨size,same⟩ := unrank big valid
  let k := key q j
  have hit : slot q k = j := same
  have loc : 29 ≤ k ∧ k < q-56 ∧ (k+1 < fork q ∨ fork q+28 ≤ k) := by
    unfold slot at hit
    dsimp only at hit
    (repeat' split at hit) <;> omega
  rcases loc.2.2 with xside|yside
  · refine ⟨k-29,by omega,?_,Or.inl ?_⟩
    · unfold slot at hit; dsimp only at hit; (repeat' split at hit) <;> omega
    change slot q (if k-29+28 < pairs q then k-29+29 else q-56+2*(k-29+28-pairs q)) = j
    rw [if_pos (by omega),Nat.sub_add_cancel loc.1,hit]
  let i := k-fork q-28
  refine ⟨i,by unfold i; omega,?_,Or.inr ?_⟩
  · unfold i
    unfold slot at hit; dsimp only at hit; (repeat' split at hit) <;> omega
  change slot q (if i+28 < pairs q then fork q+i+28 else q-56+2*(i+28-pairs q)+1) = j
  rw [if_pos (by unfold i; omega),show fork q+i+28=k by unfold i; omega,hit]

set_option maxRecDepth 8192 in
theorem warmup : ∀ j ∈ List.range 58,
    ∃ t ∈ List.range 24, (Probe.request j,t) ∈ permits ∧ t < 8+j*8 := by decide +kernel

theorem issued (big : 512 ≤ q) (valid : j < q) :
    ∃ t, (.request j,t) ∈ docket q ∧ wall q t < 8+j*8 := by
  by_cases short : j < 58
  · obtain ⟨t,r,mem,lt⟩ := warmup j (List.mem_range.mpr short)
    refine ⟨t,List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ mem))),?_⟩
    rw [wall,if_pos (List.mem_range.mp r)]
    exact lt
  obtain ⟨i,under,long,here⟩ := lookahead big (by omega) valid
  rcases here with xside|yside
  · have mem : (Probe.request j,4) ∈ ports q i := by simp [ports,probes,xside]
    exact ⟨_,atPair under mem,early big under (by decide) long⟩
  have mem : (Probe.request j,8) ∈ ports q i := by simp [ports,probes,yside]
  exact ⟨_,atPair under mem,early big under (by decide) long⟩

end Accelerando.Utf8.Dual
