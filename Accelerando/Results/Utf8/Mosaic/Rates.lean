import Accelerando.Results.Utf8.Mosaic.Purse

namespace Accelerando.Utf8.Mosaic
open Joint X86.SysV
open Hot (Caller)

variable {s : Spool} {rate peak q n d : Nat} {e : Caller}

theorem common (size : ∀ i, lines (e i) = q) (n : Nat) :
    volume e n = n*q := by
  simp [volume,demand,size,List.sum_replicate_nat,List.map_const']

theorem stamp (ok : Supply s rate peak) (paid : ∀ i, Profile (e i) rate peak) (i : Nat) :
    Ticket (channel s e i) (e i)
      (s.clock.atTick (volume e i)+fill rate peak)
      (s.clock.atTick (volume e (i+1))+fill rate peak) := by
  have t := reserveTicket (ok.shift e i) (paid i)
  change Ticket _ _ (s.clock.atTick (volume e i+0)+_) (s.clock.atTick (volume e i+0)+_+_) at t
  rw [Nat.add_zero,ok.price] at t
  rw [ok.price (volume e i),ok.price (volume e (i+1)),roll,Nat.add_mul,← Nat.add_assoc]
  exact t

/-- Simultaneous exclusion and attainment. The asymptotic axis
    is *number of independent slices*, not a fictitious infinite
    address space inside one x86 invocation. -/
theorem optimal (ok : Supply s rate peak) (paid : ∀ i, Profile (e i) rate peak)
    (size : ∀ i, lines (e i) = q) (valid : ∀ i, Accept (e i)) :
    Slope (Witness s e) (Rival s e) (q*rate) 1
      (s.clock.atTick 0+fill rate peak+19) 0 := by
  apply sustained valid size ok.price
  intro i
  have h := stamp ok paid i
  rw [ok.price (volume e i),ok.price (volume e (i+1)),common size,common size,
    Nat.mul_assoc,Nat.mul_assoc] at h
  exact h

/-- One additive charge over all the ready calls. Length, contents
    and alignment can differ. The upper side includes rejections. -/
theorem deadline (ok : Supply s rate peak) (paid : ∀ i, Profile (e i) rate peak)
    (n : Nat) : Witness s e n (s.clock.atTick (volume e n)+fill rate peak+19) :=
  attain (t:=fun i => s.clock.atTick (volume e i)+fill rate peak)
    mismatch.unsat (stamp ok paid) (by rw [ok.price (volume e n)]; omega)

theorem within (ok : Supply s rate peak) (paid : ∀ i, Profile (e i) rate peak)
    (valid : ∀ i, Accept (e i)) (big : 10*(fill rate peak+19) ≤ s.clock.atTick (volume e n)) :
    ∃ t, Witness s e n t ∧ ∀ d, Rival s e n d → 10*t ≤ 11*d := by
  refine ⟨_,deadline ok paid n,?_⟩
  intro d rival
  rw [floor valid] at rival
  omega

/-- Count only lines of accepted calls. -/
def good (e : Caller) (n : Nat) :=
  demand (fun i => if answer (Slice.base (e i)) (Slice.size (e i)) (e i).data = 1
    then lines (e i) else 0) (List.range n)

theorem charged (rival : Rival s e n d) : s.clock.atTick (good e n) ≤ d := by
  obtain ⟨seen,replay,cost⟩ := rival
  refine Nat.le_trans (s.clock.order.mpr (demand_mono ?_)) cost
  intro i hi
  split
  next yes =>
    let facts := basis (w:=64) (by decide) yes
    refine facts.distinct.length_le_of_subset ?_
    exact fun _ hk => replay.collect (List.mem_range.mp hi) (facts.essential _ hk)
  exact Nat.zero_le _

theorem mixed (ok : Supply s rate peak) (paid : ∀ i, Profile (e i) rate peak)
    (clean : 19*volume e n ≤ 20*good e n)
    (large : 200*(fill rate peak+19) ≤ 9*(volume e n*rate)) :
    ∃ t, Witness s e n t ∧ ∀ d, Rival s e n d → 10*t ≤ 11*d := by
  refine ⟨_,deadline ok paid n,?_⟩
  intro d rival
  have due := charged rival
  have le := Nat.mul_le_mul_right rate clean
  rw [Nat.mul_assoc,Nat.mul_assoc] at le
  rw [ok.price] at due ⊢
  omega

end Accelerando.Utf8.Mosaic
