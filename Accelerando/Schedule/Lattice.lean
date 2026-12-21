import Accelerando.Schedule.Tariff

namespace Accelerando.Joint
variable {R X : Type} {T U c : Nat} {v : Refill T} {w : Refill U}

/-- Same credits, different peak. Quantization may save enough
    burst to reuse a bucket designed for the smaller quantum. -/
structure Lattice (v : Refill T) (w : Refill U) (c : Nat) : Prop where
  same : w.credit = v.credit
  quantum : 0 < c
  divides : c ∣ U
  supply : ∀ t, c ∣ v.credit t
  fits : U - c ≤ T - 1

theorem Lattice.burst (h : Lattice v w c) {a b : Nat} (ab : a ≤ b) :
    (w.pulses.count b - w.pulses.count a)*U ≤ v.credit b - v.credit a + (T-1) := by
  have more := w.interval ab
  rw [h.same] at more
  have multiple : c ∣ v.credit b - v.credit a + U - (w.pulses.count b - w.pulses.count a)*U :=
    Nat.dvd_sub (Nat.dvd_add (Nat.dvd_sub (h.supply b) (h.supply a)) h.divides)
      (Nat.dvd_mul_left_of_dvd h.divides _)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt more) multiple
  have := h.fits
  omega

theorem Lattice.retime (h : Lattice v w c) {fees : X → List Nat} {plan : X → Plan R}
    {xs : List X} (len : ∀ x ∈ xs, (plan x).length = (fees x).length)
    (peak : Bucket.Peak U (bills fees plan xs)) :
    Metered v fees (fun x => (plan x).map w.pulses.warp) xs := by
  refine ⟨fun x mem => by rw [List.length_map,len x mem],?_⟩
  simp only [bills,Bucket.bill.move,← List.map_flatMap]
  intro a b ab
  rw [Bucket.moved]
  exact Nat.le_trans (peak.envelope ..) (h.burst ab)

theorem Lattice.constant {r : Nat} (lo : 0 < r) (hi : r ≤ T) (hi' : r ≤ U)
    (pos : 0 < c) (price : c ∣ U) (rate : c ∣ r) (fits : U-c ≤ T-1) :
    Lattice (Refill.constant lo hi) (Refill.constant lo hi') c :=
  ⟨rfl,pos,price,fun _ => Nat.dvd_mul_left_of_dvd rate _,fits⟩

end Accelerando.Joint
