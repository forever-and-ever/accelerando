import Accelerando.Results.Crucible.Compose

namespace Accelerando.Crucible
open Joint V3.Conveyor Rhythm
open Widen (Slice)

structure Request where
  slice : Slice
  g : Nat
  t : Nat
  fit : Fit slice g t
  tick : Nat

def Request.cycles (r : Request) := 4*(r.t*r.g)
def Request.path (r : Request) := through r.g r.t
def Request.script (r : Request) (a : Nat) := beats a r.g r.t
def Request.ticket (r : Request) : Rail.Ticket Port := ⟨r.cycles,Scoreboard.plan ∘ r.script⟩

def line : Service.Stage Request Port :=
  ⟨1,9,reserve,rail,tickets ∘ Request.path,Request.ticket⟩

theorem Request.price (r : Request) : r.slice.units = 2*r.cycles := by
  rw [r.fit.sectors,cycles];omega

theorem Request.positive (r : Request) : 0 < r.cycles :=
  Nat.mul_pos (by decide) (Nat.mul_pos r.fit.trips r.fit.stepped)

theorem honored (r : Request) : Rail.Honored rail r.ticket :=
  fun a => (checked r.fit a).paid.cash

theorem placedAt (r : Request) (a : Nat) :
    placed .single (tickets r.path) (r.ticket.place a) := by
  have ok := checked r.fit a
  have fit := (ok.order.weaken (s:=Scoreboard.empty 0)
    ⟨Nat.zero_le _,fun _ => Nat.zero_le _⟩).placed
  rw [ok.path] at fit
  exact fit

theorem valid : line.Valid where
  positive := by decide
  valid := funded
  charged := honored
  legal := placedAt
  starts r a := by change Service.From (a/1) _; rw [Nat.div_one]; exact (checked r.fit a).ready
  ends r a := by
    change Done _ ((a + r.cycles + 0)/1 + 9)
    rw [Nat.div_one]
    exact (checked r.fit a).done

/-- One copy suffices for the ordinary structural interval. -/
theorem repeats (r : Request) :
    Repeats supply (tickets r.path) r.cycles [r.ticket.place 0] := by
  have paid : Rail.Valid rail supply 1 1 := ⟨funded.positive,funded.cycle,fun _ _ => rfl,by decide +kernel⟩
  have ok := Rail.Valid.repeat Request.ticket paid (n:=1) (k:=r.cycles) (x:=r)
    (jobs:=tickets r.path) (by decide) r.positive (honored r) (placedAt r)
    (show 1*r.ticket.count ≤ r.cycles*1 by simp [Request.ticket])
  simpa [Rail.placedAt,Rail.number] using ok

def amounts (p : Tariff) (r : Request) := fees p r.path

theorem exactCost (p : Tariff) (r : Request) : (amounts p r).sum = r.cycles*p.peak := by
  rw [amounts,Request.path,attained p r.fit,r.price,Tariff.peak,Nat.mul_comm 2 r.cycles,Nat.mul_assoc]

theorem peak (p : Tariff) (xs : List Request) (release : Request → Nat) :
    Bucket.Peak p.peak (bills (amounts p ∘ Prod.snd) line.atSlot (line.bookings release xs)) := by
  refine Shadow.fund ?_ (valid.complete release xs).pooled (ceiling p)
  intro q _
  exact menu p (checked q.2.fit q.1).path

variable (p : Tariff) (v : Refill p.peak)

theorem regulate {xs : List Request} (release : Request → Nat)
    (sorted : Service.Ordered release xs) {d : Nat}
    (clocked : v.pulses.floor line release xs + 9 ≤ v.pulses.count d) :
    line.Regulated supply (amounts p) v release xs d := by
  refine Service.Stage.quench valid (fun x => straight x.path) ?_
    (fun x => V3.Conveyor.size p x.path) (peak p xs) sorted clocked
  intro u _
  change reserve u 0 ≤ supply u 0
  cases u <;> decide

theorem online {xs : List Request} (sorted : Service.Ordered Request.tick xs) :
    line.Regulated supply (amounts p) v Request.tick xs
      (v.pulses.endAt (v.pulses.floor line Request.tick xs + 9)) :=
  regulate p v _ sorted (v.pulses.deadline.mp (Nat.le_refl _))

theorem batch (xs : List Request) :
    line.Regulated supply (amounts p) v (fun _ => 0) xs
      (v.pulses.endAt (demand Request.cycles xs + 9)) := by
  apply regulate p v
  · exact List.pairwise_of_forall (fun _ _ => Nat.le_refl _)
  rw [Service.Stage.idle _ _ (show line.width = 1 from rfl)]
  exact v.pulses.deadline.mp (Nat.le_refl _)

end Accelerando.Crucible
