import Accelerando.Core.Invoice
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

/-- A rival may enjoy a completely different supply calendar.
    This criterion is necessary against the relaxation, as well as
    sufficient. It does not assume common input lengths. -/
theorem spread {r : Spool} {a b : Nat} (ok : Supply s rate peak)
    (paid : ∀ i, Profile (e i) rate peak) (valid : ∀ i, Accept (e i)) :
    Sustains (Witness s e) (Rival r e) a b ↔
      ∃ k, ∀ n, a*s.clock.atTick (volume e n) ≤ b*r.clock.atTick (volume e n)+k := by
  refine Sustains.prices (i:=fill rate peak+19) (j:=0) (p:=0) (q:=0)
    (fun n => ⟨_,deadline ok paid n,by omega⟩)
    (fun h => h.service valid) (fun n => ⟨_,(floor valid).mpr (Nat.le_refl _),Nat.le_refl _⟩)
    (fun h => (floor valid).mp h)

/-- Even an unlimited startup allowance cannot accommodate a
    larger constant price split on a sustained accepted stream. -/
theorem constant {r : Spool} {a b price : Nat} (ok : Supply s rate peak)
    (paid : ∀ i, Profile (e i) rate peak) (valid : ∀ i, Accept (e i))
    (size : ∀ i, lines (e i) = q) (positive : 0 < q)
    (other : ∀ i, r.clock.atTick i = r.clock.atTick 0+i*price) :
    Sustains (Witness s e) (Rival r e) a b ↔ a*rate ≤ b*price := by
  rw [spread ok paid valid]
  constructor
  · rintro ⟨k,h⟩
    apply Nat.le_of_mul_le_mul_left _ positive
    apply Sustains.linear.mp
    refine ⟨b*r.clock.atTick 0+k,fun n => ?_⟩
    have le := h n
    rw [ok.price,other (volume e n),common size,Nat.mul_add,Nat.mul_add b,
      Nat.mul_left_comm a,Nat.mul_left_comm b, Nat.mul_assoc n, Nat.mul_assoc n] at le
    omega
  intro cheaper
  refine ⟨a*s.clock.atTick 0,fun n => ?_⟩
  rw [ok.price,other (volume e n),Nat.mul_add,Nat.mul_add b,
    Nat.mul_left_comm a,Nat.mul_left_comm b]
  have := Nat.mul_le_mul_left (volume e n) cheaper
  omega

def overhead (s : Spool) (rate peak : Nat) :=
  s.clock.atTick 0+fill rate peak+19

theorem invoice {r : Spool} (ok : Supply s rate peak) (rival : Rival r e n d) :
    Invoice 1 (s.clock.atTick (volume e n)+fill rate peak+19) d
      (volume e n*rate+overhead s rate peak) (r.clock.atTick (good e n)) := by
  constructor
  · rw [Nat.mul_one,ok.price,overhead]; omega
  rw [Nat.mul_one]
  exact charged rival

/-- The mix and the pricing can both vary. The chosen deadlines
    are fixed before any rival schedule is given. -/
theorem stressed {I : Type} (xs : List I) (mass : I → Nat)
    (w r : I → Spool) (x : I → Caller) (m p h : I → Nat)
    (ok : ∀ i ∈ xs, Supply (w i) (p i) (h i))
    (paid : ∀ i ∈ xs, ∀ j, Profile (x i j) (p i) (h i))
    (size : 40*total xs mass (fun i => overhead (w i) (p i) (h i)) ≤
      total xs mass (fun i => volume (x i) (m i)*p i))
    (clean : 49*total xs mass (fun i => volume (x i) (m i)*p i) ≤
      50*total xs mass (fun i => good (x i) (m i)*p i))
    (price : 20*total xs mass (fun i => good (x i) (m i)*p i) ≤
      21*total xs mass (fun i => (r i).clock.atTick (good (x i) (m i)))) :
    ∃ t, (∀ i ∈ xs, Witness (w i) (x i) (m i) (t i)) ∧
      ∀ d, (∀ i ∈ xs, Rival (r i) (x i) (m i) (d i)) →
        10*total xs mass t ≤ 11*total xs mass d := by
  refine ⟨fun i => (w i).clock.atTick (volume (x i) (m i))+fill (p i) (h i)+19,
    fun i hi => deadline (ok i hi) (paid i hi) _,fun d rivals => ?_⟩
  exact Invoice.headroom xs mass (by decide : 0 < 1)
    (fun i hi => invoice (ok i hi) (rivals i hi)) size clean price

end Accelerando.Utf8.Mosaic
