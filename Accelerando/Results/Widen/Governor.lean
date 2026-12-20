import Accelerando.Results.Widen.Optimal
import Accelerando.Models.V3.Impulse

namespace Accelerando.Widen
open Joint V3.Conveyor

theorem supplyAt (c : Cadence) : c.Envelope line (c.interrupt line .write) .write :=
  c.concrete line .write (fun _ _ => rfl) rfl

variable {c : Cadence} {cap : Supply Port}
    (calendar : c.Envelope line cap .write)

include calendar

theorem online {xs : List Request} (order : Service.Ordered Request.tick xs) :
    c.Served line cap Request.tick xs (c.endAt (c.floor line Request.tick xs + 11)) :=
  Cadence.serve calendar valid (fun _ => immediate _) order
    (c.deadline.mp (Nat.le_refl _))

variable {K : Type} [DecidableEq K] {xs : List (Trial K)} {d : Nat}

theorem blackout (order : Service.Ordered Request.tick (xs.map Trial.request))
    (rival : Batch cap Trial.jobs Trial.plan xs d) :
    c.floor line Request.tick (xs.map Trial.request) ≤ c.count d := by
  apply Cadence.cut (lag:=0) calendar valid Trial.request rival order (fun y _ => y.release)
    (fun y _ => clear y.ops)
  intro y hy
  exact ⟨Nat.lt_of_lt_of_le (by decide : 0 < 26) y.request.slice.large,
    Nat.le_trans (mandatory y.admitted y.correct y.legal y.hostile y.ran)
      (written _ (rival.localFit y hy))⟩

/-- Wall time: after a rival's deadline the controller needs
    at most eleven more full store openings, regardless of history. -/
theorem catchup (order : Service.Ordered Request.tick (xs.map Trial.request))
    (rival : Batch cap Trial.jobs Trial.plan xs d) {delta : Nat}
    (openings : c.count d + 11 ≤ c.count (d+delta)) :
    c.Served line cap Request.tick (xs.map Trial.request) (d+delta) :=
  Cadence.chase (d:=d) (lag:=0) calendar valid (fun _ => immediate _) order
    (blackout calendar order rival) openings

end Accelerando.Widen
