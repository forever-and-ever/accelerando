import Accelerando.Bounds.Sluice

namespace Accelerando.Joint

variable {s : Sluice} {p : Pool} {K : Type} {g d : Nat}

/-- A single phase relation discharges every occupancy inequality
    whose sustained charge fits the price. There is no rounding
    payment per constraint or per request. -/
theorem Pool.Scale.spacing (c : p.Scale g) {i j m t : Nat}
    (enough : t*p.channels ≤ p.latency*m) (apart : i+m*g ≤ j) :
    c.time i + t ≤ c.time j := by
  have add := Nat.mul_le_mul_right g enough
  rw [Nat.mul_assoc t,Nat.mul_comm p.channels,Nat.mul_assoc p.latency] at add
  have wait := Nat.mul_le_mul_right p.latency apart
  rw [Nat.add_mul,Nat.mul_comm (m*g)] at wait
  have step : i*p.latency + t*(g*p.channels) ≤ j*p.latency := by omega
  have h := Nat.div_le_div_right (c:=g*p.channels) step
  rw [Nat.add_mul_div_right _ _ (Nat.mul_pos c.step p.openLane)] at h
  exact h

namespace Sluice

theorem Rate.calendar {need : K → Prop} {idx : K → Nat} (rate : s.Rate p)
    (c : p.Scale g) (a : Nat)
    (unique : ∀ x y, need x → need y → idx x = idx y → x = y)
    (endAt : ∀ k, need k → c.time (a+idx k*g) + s.transit ≤ d) :
    s.Fits need (fun k => c.time (a+idx k*g)) d := by
  refine rank endAt idx unique ?_
  intro b hb i j _ _ dist
  apply c.spacing (rate.space _ hb)
  rw [Nat.add_assoc,← Nat.add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ dist) _

/-- Transfer a virtual pool certificate. The index, plan and
    opening times are unchanged, even between release epochs. -/
theorem Rate.lift {r : Nat → Nat} {n : Nat} {need : Nat × K → Prop} {idx : Nat × K → Nat}
    (rate : s.Rate p) (safe : s.transit ≤ p.latency) (c : p.Scale g) (a : Nat)
    (ok : p.Ledger r n d need (fun k => c.launch a (idx k))) :
    s.Ledger r n d need (fun k => (c.launch a (idx k)).start) := by
  refine ⟨rate.calendar c a (idx:=idx) ?_ ?_,ok.last,ok.fresh⟩
  · intro x y hx hy eq
    apply Classical.byContradiction
    intro ne
    have h := ok.paid.separate x y hx hy (by rw [eq]) (by rw [eq]; exact Nat.le_refl _) ne
    rw [Pool.Fill.ready,eq] at h
    have := p.delayed
    omega
  exact fun k hk => Nat.le_trans (Nat.add_le_add_left safe _) (ok.paid.done k hk)

end Sluice
end Accelerando.Joint
