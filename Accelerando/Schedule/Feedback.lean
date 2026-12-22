import Accelerando.Schedule.Clutch
import Accelerando.Schedule.Slip
import Accelerando.Schedule.Stall
import Accelerando.Schedule.Wiring

namespace Accelerando.Joint

variable {g : Gear} {s : Sluice} {drain : Nat}

def Gear.motor (g : Gear) (room : g.reach ≤ drain) (hole : Nat) : Convoy g.reference where
  stride := g.gap
  offset := g.gap
  lag := drain*g.gap
  drain := drain
  hole := hole
  scale := ⟨g.steps,Nat.le_refl _⟩
  clear := Nat.le_refl _
  flush := by
    rw [Nat.add_comm g.gap]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ room) _

namespace Pacer
variable (v : Pacer g s) (room : g.reach ≤ drain) (hole : Nat) (r w : Nat → Nat)

theorem straight (t : Nat) : (g.motor room hole).scale.time t = t :=
  Nat.mul_div_cancel t (Nat.mul_pos g.steps g.room)

theorem booked (n : Nat) :
    v.clock.atTick ((g.motor room hole).deadline (v.clock.count ∘ r) w n) =
      v.horizon drain r w n := by
  rw [Convoy.deadline,straight,Convoy.boundary]
  unfold horizon
  rw [← v.mark,Nat.add_mul]
  rfl

theorem openAt (i : Nat) :
    v.clock.atTick ((g.motor room hole).scale.launch g.gap i).start = v.offer (i+1) := by
  rw [Pool.Scale.launch,straight,← v.mark,Nat.succ_mul,Nat.add_comm]
  rfl

theorem delivered (i : Nat) :
    v.clock.atTick ((g.motor room hole).scale.launch g.gap i).start + s.transit ≤
      v.clock.atTick ((g.motor room hole).scale.launch g.gap i).ready := by
  rw [openAt,Pool.Scale.delivery,straight]
  change _ ≤ v.clock.atTick (g.gap+(i+g.reach)*g.gap)
  rw [Nat.add_comm g.gap,← Nat.succ_mul,v.mark]
  change _ ≤ v.offer (i+g.reach+1)
  rw [Nat.add_right_comm i g.reach]
  exact v.reserve _

variable {r w} {d n : Nat}

theorem ledger {idx : Pool.Key → Nat}
    (ok : g.reference.Ledger (v.clock.count ∘ r) n d (Pool.active w n)
      (fun k => (g.motor room hole).scale.launch g.gap (idx k))) :
    s.Ledger r n (v.clock.atTick d) (Pool.active w n)
      (fun k => v.clock.atTick ((g.motor room hole).scale.launch g.gap (idx k)).start) := by
  refine ⟨Sluice.rank ?_ (fun k => idx k+1) ?_ ?_,fun i hi => v.clock.released.mp
    (ok.last i hi),fun k hk => ⟨(ok.fresh k hk).1,v.clock.released.mp (ok.fresh k hk).2⟩⟩
  · intro k hk
    exact Nat.le_trans (v.delivered room hole _) (v.clock.order.mpr (ok.paid.done k hk))
  · intro x y hx hy eq
    have same := Nat.succ.inj eq
    refine Classical.byContradiction fun ne => ?_
    have bad := ok.paid.separate x y hx hy (by rw [same]) (by rw [same]; exact Nat.le_refl _) ne
    rw [Pool.Fill.ready,same] at bad
    have := g.reference.delayed
    omega
  intro b hb i j _ _ le
  rw [openAt,openAt]
  exact v.spaced hb le

variable {R G : Type} [DecidableEq G] [DecidableEq R]
  {cap : Supply R} {slot : Nat → Nat → Nat}
  {tape : Nat → Station.Tape Nat G R} {plan : Nat → Plan R}

/-- Only committed ranks need a launch. They all consume credits and
    drain, even when a call stops before demanding the last ones. -/
theorem retime {consumed : Nat → Nat}
    (simple : ∀ i, i < n → Cadence.Immediate (plan i))
    (fixed : ∀ u t, cap u t = cap u 0)
    (ok : Dock g.reference cap (v.clock.count ∘ r) w tape n d plan
      ((g.motor room hole).fill (v.clock.count ∘ r) w) consumed) :
    s.Coupled cap r w tape n (v.clock.atTick d) (fun i => (plan i).map v.clock.warp)
      (fun k => v.clock.atTick
        ((g.motor room hole).fill (v.clock.count ∘ r) w k).start) consumed := by
  let u := g.motor room hole
  let c := v.clock
  have core := ok.core
  have stall := c.paidBatch core (fun i hi => simple i (List.mem_range.mp hi)) (limit:=cap)
    (fun u t => by rw [fixed u t,fixed u (c.atTick t)]; exact Nat.le_refl _)
  have last : c.endAt d ≤ c.atTick d := c.deadline.mpr (by rw [c.current]; exact Nat.le_refl _)
  have billed := v.ledger room hole (idx:=u.index (c.count ∘ r) w) (r:=r) ok.pool
  refine ⟨⟨stall.localFit,stall.pooled,fun k hk => Nat.le_trans (stall.done k hk) last⟩,
    fun i hi => c.activeRelease (ok.openAt i hi),billed,?_⟩
  intro i hi
  rw [Station.log_map _ _ _ c.atTick (fun _ => rfl)]
  apply (ok.link i hi).warp
  · exact fun _ _ lt => Nat.lt_of_not_ge fun bad => Nat.not_le_of_gt lt (c.order.mp bad)
  exact fun k _ le => Nat.le_trans (v.delivered room hole _) (c.order.mpr le)

/-- Retime one coupled run: the physical read key and its instruction
    match survive both permutation and a halt of arbitrary duration. -/
theorem couple (layout : ∀ i, i < n → Wiring (w i) (slot (w i)))
    (simple : ∀ i, i < n → Cadence.Immediate (plan i))
    (fixed : ∀ u t, cap u t = cap u 0)
    (ok : Dock g.reference cap (v.clock.count ∘ r) w
      (fun i => (tape i).map (Station.relabel (slot (w i)) (slot (w i)))) n d plan
      ((g.motor room hole).fill (v.clock.count ∘ r) w)) :
    s.Coupled cap r w tape n (v.clock.atTick d) (fun i => (plan i).map v.clock.warp)
      (fun k => v.clock.atTick
        ((g.motor room hole).fill (v.clock.count ∘ r) w (Sluice.via w slot k)).start) := by
  have paid := v.retime room hole simple fixed ok
  have core := paid.core
  simp only [Station.tasks,Station.core,List.map_map,Function.comp_def,Station.relabel] at core
  refine ⟨core,paid.released,paid.ledger.wire layout,?_⟩
  intro i hi
  have link := paid.link i hi
  rw [Station.log_rekey] at link
  have connected := Tether.wire (layout i hi) link (h:=fun k => v.clock.atTick
    ((g.motor room hole).fill (v.clock.count ∘ r) w (i,slot (w i) k)).start+s.transit)
    (fun _ => Nat.le_refl _)
  exact connected

end Pacer
end Accelerando.Joint
