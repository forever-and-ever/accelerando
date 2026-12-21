import Accelerando.Schedule.Slip

namespace Accelerando.Joint.Pacer

variable {g h : Gear} {s : Sluice} {p : Pool}

/-- Faster issue and more reach never invalidate an old opportunity stream. -/
def relax (v : Pacer g s) (gap : h.gap ≤ g.gap) (reach : g.reach ≤ h.reach) : Pacer h s where
  offer := v.offer
  holds := by
    intro b hb i
    rcases List.mem_cons.mp hb with rfl|more
    · exact Nat.le_trans (Nat.add_le_add_left gap _) (v.step i)
    rcases List.mem_cons.mp more with rfl|old
    · exact Nat.le_trans (v.reserve i) (v.sorted (Nat.add_le_add_left reach i))
    exact v.spaced old (Nat.le_refl _)

theorem critical (rate : (g.guard s).Rate p) {b : Pool} (hb : b ∈ (g.guard s).rules)
    (tight : p.latency*b.channels ≤ b.latency*p.channels) : b.channels ≤ g.reach := by
  have cost : s.transit*p.channels ≤ p.latency*g.reach :=
    rate.space _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have gap := pace rate
  have le := (g.guard s).returns _ hb
  change b.latency ≤ max s.transit g.gap at le
  apply Nat.le_of_mul_le_mul_left _ p.delayed
  apply Nat.le_trans tight
  rcases Nat.le_total s.transit g.gap with l|l
  · rw [Nat.max_eq_right l] at le
    exact Nat.le_trans (Nat.mul_le_mul_right _ le) (Nat.le_trans gap
      (Nat.le_mul_of_pos_right _ g.room))
  rw [Nat.max_eq_left l] at le
  exact Nat.le_trans (Nat.mul_le_mul_right _ le) cost

/-- No price or saturation assumption. The denominator discounts the
    largest possible advance of the reference service. -/
theorem headway (v : Pacer g s) (gap : h.gap ≤ g.gap) (reach : g.reach ≤ h.reach)
    (i j : Nat) :
    (eager h s).offer i * j ≤ v.offer (j+g.reach-1) * i := by
  obtain ⟨p,rate⟩ := g.price s
  obtain ⟨b,rule,tight⟩ := rate.tight
  have small := critical rate rule tight
  have one := b.openLane
  let u := eager g s
  have hi : (eager h s).offer i * p.channels ≤ i*p.latency :=
    Nat.le_trans (Nat.mul_le_mul_right _ ((u.relax gap reach).earliest i))
      ((phase rate rule tight).late i)
  let k := j+g.reach-1
  have lo : j*p.latency ≤ v.offer k * p.channels := by
    have a := (phase rate rule tight).early k
    have bnd := Nat.mul_le_mul_right p.channels (v.earliest k)
    have advance := Nat.mul_le_mul (show b.channels-1 ≤ g.reach-1 by omega)
      (Nat.sub_le p.latency (g.gap*p.channels))
    have eq : k*p.latency = j*p.latency+(g.reach-1)*p.latency := by
      rw [← Nat.add_mul,show k = j+(g.reach-1) by unfold k; omega]
    omega
  apply Nat.le_of_mul_le_mul_right _ p.openLane
  rw [Nat.mul_right_comm, Nat.mul_right_comm (v.offer _) i]
  apply Nat.le_trans (Nat.mul_le_mul_right j hi)
  rw [Nat.mul_right_comm, Nat.mul_comm i j, ← Nat.mul_right_comm]
  exact Nat.mul_le_mul_right i lo

end Accelerando.Joint.Pacer
