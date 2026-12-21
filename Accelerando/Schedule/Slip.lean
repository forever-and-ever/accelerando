import Accelerando.Schedule.Gear
import Accelerando.Schedule.Booking
import Accelerando.Schedule.Serial

namespace Accelerando.Joint

variable {s : Sluice} {g : Gear} {p q : Pool}

theorem Pool.exchange {a b c : Pool}
    (ab : a.latency*b.channels ≤ b.latency*a.channels)
    (bc : b.latency*c.channels ≤ c.latency*b.channels) :
    a.latency*c.channels ≤ c.latency*a.channels := by
  have left := Nat.mul_le_mul_right c.channels ab
  have right := Nat.mul_le_mul_right a.channels bc
  apply Nat.le_of_mul_le_mul_right _ b.openLane
  simp only [Nat.mul_comm,Nat.mul_left_comm] at left right ⊢
  omega

private theorem dearest (a : Pool) (xs : List Pool) :
    ∃ p ∈ a::xs, ∀ b ∈ a::xs, b.latency*p.channels ≤ p.latency*b.channels := by
  induction xs generalizing a with
  | nil => exact ⟨a,List.mem_cons_self,fun b hb => by simp at hb; subst b; exact Nat.le_refl _⟩
  | cons b xs ih =>
    obtain ⟨c,here,price⟩ := ih b
    rcases Nat.le_total (a.latency*c.channels) (c.latency*a.channels) with ac|ca
    · refine ⟨c,List.mem_cons_of_mem _ here,?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl|rest
      · exact ac
      exact price d rest
    refine ⟨a,List.mem_cons_self,?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl|rest
    · exact Nat.le_refl _
    exact Pool.exchange (price d rest) ca

theorem Gear.price (g : Gear) (s : Sluice) : ∃ p, (g.guard s).Rate p := by
  obtain ⟨p,chosen,cap⟩ := dearest g.spacing (g.reachLimit s :: s.rules)
  exact ⟨p,cap,p,chosen,Nat.le_refl _⟩

theorem Gear.surcharge (rate : (g.guard s).Rate p) (base : s.Rate q) :
    q.latency*p.channels ≤ p.latency*q.channels := by
  obtain ⟨b,hb,eq⟩ := base.tight
  exact Pool.exchange eq (rate.space b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)))

/-- Precisely where the reservations of the controller cost nothing. -/
theorem Gear.covered (base : s.Rate p) :
    (g.guard s).Rate p ↔
      g.gap*p.channels ≤ p.latency ∧ s.transit*p.channels ≤ p.latency*g.reach := by
  constructor
  · intro rate
    exact ⟨Pacer.pace rate,rate.space _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  rintro ⟨freq,reach⟩
  obtain ⟨b,hb,eq⟩ := base.tight
  refine ⟨?_,b,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb),eq⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl|more
  · simpa [Gear.spacing] using freq
  rcases List.mem_cons.mp more with rfl|old
  · exact reach
  exact base.space a old

namespace Pacer
variable {v : Pacer g s} {delay advance : Nat}

def horizon (v : Pacer g s) (drain : Nat) (r w : Nat → Nat) (n : Nat) :=
  v.offer (Pool.Booking.tail g.reference drain (v.clock.count ∘ r) w n + drain)

theorem Phase.missed (phase : v.Phase p delay advance) {t k : Nat}
    (lost : k < g.reference.ceiling (v.clock.count t)) :
    k*p.latency ≤ t*p.channels + advance := by
  have h : k*g.gap < v.clock.count t := by
    have le := Nat.mul_le_mul_right g.reference.latency lost
    rw [Nat.succ_mul] at le
    have old := (g.reference.round (v.clock.count t)).2
    have less : k*(g.gap*g.reach) < v.clock.count t * g.reach := by
      simp only [Gear.reference] at old le
      omega
    rw [← Nat.mul_assoc] at less
    exact Nat.lt_of_not_ge fun bad => Nat.not_le_of_gt less (Nat.mul_le_mul_right _ bad)
  rw [v.clock.before,v.mark] at h
  exact Nat.le_trans (phase.early k)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_of_lt h)) _)

theorem Phase.regret (phase : v.Phase p delay advance) (drain : Nat) (r w : Nat → Nat)
    (n : Nat) :
    v.horizon drain r w n * p.channels ≤ p.frontier r w n +
      (max 1 drain + drain)*p.latency + delay + advance := by
  have bound := Pool.Booking.restartBound g.reference drain (v.clock.count ∘ r) w
    p r advance (fun _ _ h => phase.missed h) n
  unfold horizon
  refine Nat.le_trans (phase.late _) ?_
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem Phase.burst (phase : v.Phase p delay advance) (drain : Nat) (w : Nat → Nat)
    (n : Nat) :
    v.horizon drain (fun _ => 0) w n * p.channels ≤
      (demand w (List.range n)+drain)*p.latency + delay := by
  unfold horizon
  rw [show (v.clock.count ∘ (fun _ : Nat => 0)) = (fun _ => 0) from rfl,
    Pool.Booking.full]
  exact phase.late _

end Pacer
end Accelerando.Joint
