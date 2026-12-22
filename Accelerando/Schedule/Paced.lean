import Accelerando.Schedule.Salvo
import Accelerando.Schedule.Cutover

namespace Accelerando.Joint.Pacer
open Scoreboard

variable {g : Gear} {s : Sluice} {G R : Type} (v : Pacer g s) {d : Nat}
  (room : g.reach ≤ d) (hole : Nat) (r w : Nat → Nat)

def embed (score : Nat → Score G R) (i : Nat) :=
  v.clock.nest ((g.motor room hole).time (v.clock.count ∘ r) w i (score i))

def work (score : Nat → Score G R) (i : Nat) :=
  ((g.motor room hole).placement (v.clock.count ∘ r) w i (score i)).map v.clock.warp

def send (k : Pool.Key) :=
  v.clock.atTick ((g.motor room hole).fill (v.clock.count ∘ r) w k).start

variable {A : Type} {c : Nat → Cutover A} {cut : Nat → Nat}
  (steps : ∀ i, (c i).handoff (cut i) = w i*g.gap)

theorem origin (room : g.reach ≤ d) (hole : Nat) (w : Nat → Nat) (steps : ∀ i, (c i).handoff (cut i) = w i*g.gap) (i : Nat) :
    Cutover.origin c cut i = (g.motor room hole).origin (fun _ => 0) w i := by
  let p := g.reference
  have low := (p.round 0).2
  have nil : p.ceiling 0 = 0 := by
    rw [Nat.zero_mul,Nat.zero_add] at low
    apply Classical.byContradiction
    intro bad
    have := Nat.le_mul_of_pos_left p.latency (show 0 < p.ceiling 0 by omega)
    omega
  have eq (j : Nat) :
      Pool.Booking.start p d (fun _ => 0) w j = Pool.Booking.tail p d (fun _ => 0) w j := by
    rw [Pool.Booking.start,Pool.Booking.resume,nil,if_pos (Nat.zero_le _)]
  change _ = Pool.Booking.start p d (fun _ => 0) w i * g.gap
  induction i with
  | zero => rw [eq,Pool.Booking.tail,Nat.zero_mul]; rfl
  | succ j ih => rw [Cutover.origin,steps,ih,eq (j+1),Pool.Booking.endAt,Nat.add_mul]

include steps

theorem embedded (score : Nat → Score G R) (i t : Nat) :
    (v.embed room hole (fun _ => 0) w score i).atTick t =
      v.clock.atTick (Cutover.origin c cut i + (score i).clock.atTick t) := by
  rw [origin room hole w steps]
  exact congrArg v.clock.atTick (straight room hole _)

theorem sent (i j : Nat) :
    v.send room hole (fun _ => 0) w (i,j) =
      v.clock.atTick (Cutover.origin c cut i + (j+1)*g.gap) := by
  rw [origin room hole w steps,Nat.succ_mul,Nat.add_comm (j*g.gap)]
  unfold send
  exact congrArg v.clock.atTick (((g.motor room hole).opens (fun _ => 0) w i j).trans (straight room hole _))

omit steps

variable [DecidableEq G] [DecidableEq R]
  {score : Nat → Score G R} {tape : Nat → Station.Tape Nat G R}
  {used size : Nat → Nat} {rank : Nat → Nat → Nat}
  {cap : Supply R} {n age width : Nat} {unit : R}

/-- Lift local admission to a single concrete plan for the reorder
    store, execution resources and physical memory addresses. -/
theorem deploy (admit : ∀ i, i < n →
      (g.motor room hole).Admitted cap (w i)
        ((tape i).map (Station.relabel (rank i) (rank i))) (score i) (used i))
    (bound : ∀ i, i < n → Bounded unit (score i).age (score i).span (score i).tile)
    (young : ∀ i, i < n → (score i).age ≤ age)
    (fixed : ∀ u t, cap u t = cap u 0) (rate : ∀ t, cap unit t ≤ width)
    (layout : ∀ i, i < n → Wiring (size i) (rank i))
    (fits : ∀ i, i < n → used i ≤ w i ∧ w i ≤ size i) :
    Quarters unit score (v.embed room hole r w score) (v.work room hole r w score)
      n (v.horizon d r w n) (2*(age*width)) width ∧
    s.Salvo cap r w used rank tape n (v.horizon d r w n) (v.work room hole r w score)
      (fun k => v.send room hole r w (k.1,rank k.1 k.2)) := by
  let m := g.motor room hole
  let a := v.clock.count ∘ r
  have seats := m.quarters a w admit bound rate young
  have dock := m.assemble a w admit fixed
  have simple : ∀ i, i < n → Cadence.Immediate (m.placement a w i (score i)) := by
    intro i hi job mem
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    exact (admit i hi).core.instant j hj
  have frame := v.retime room hole (r:=r) simple fixed dock
  rw [← v.booked room hole]
  exact ⟨seats.stall v.clock,Sluice.scatter (tape:=tape) (start:=v.send room hole r w)
    frame layout fits⟩

end Accelerando.Joint.Pacer
