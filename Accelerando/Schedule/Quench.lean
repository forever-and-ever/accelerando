import Accelerando.Schedule.Tariff

namespace Accelerando.Joint
open Service

variable {X R : Type} {T : Nat}

theorem Service.emptyStart (xs : List X) (q : X → Nat) (w a : Nat) :
    finish w (fun _ => 0) q a xs = a + demand q xs := by
  induction xs generalizing a with
  | nil => simp [finish,demand]
  | cons x xs ih =>
    rw [finish,ih]
    simp [beginAt,demand,Nat.add_assoc]

theorem Refill.fixed {r : Nat} (pos : 0 < r) (cap : r ≤ T) (n : Nat) :
    (Refill.constant pos cap).pulses.endAt (n+1) = n*T/r + 1 := by
  let v := Refill.constant pos cap
  have step (d : Nat) : v.pulses.endAt (n+1) ≤ d ↔ n*T/r+1 ≤ d := by
    rw [v.pulses.deadline,show n+1 ≤ _ ↔ n < v.pulses.count d by rfl,v.crosses]
    exact (Nat.div_lt_iff_lt_mul pos).symm
  exact Nat.le_antisymm ((step _).mpr (Nat.le_refl _)) ((step _).mp (Nat.le_refl _))

/-- Sustained rate in integer units: enough payment by d means
    at most d·rate plus one burst. A matching service policy
    costs at most one additional term for its entire pipeline. -/
theorem Refill.response {r : Nat} (pos : 0 < r) (cap : r ≤ T) (n lag : Nat) :
    let d := (Refill.constant pos cap).pulses.endAt (n+lag)
    d*r ≤ n*T + lag*T := by
  dsimp only
  rw [← Nat.add_mul]
  cases n+lag with
  | zero => simp [Cadence.endAt]
  | succ k =>
    rw [fixed,Nat.succ_mul,Nat.succ_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) cap

namespace Service.Stage
variable [DecidableEq R] {g : Stage X R} {limit : Supply R} {v : Refill T}
   {fees : X → List Nat} {release : X → Nat} {xs : List X} {d : Nat}

structure Regulated (g : Stage X R) (limit : Supply R) (fees : X → List Nat)
    (v : Refill T) (release : X → Nat) (xs : List X) (d : Nat) : Prop where
  done : v.pulses.Served g limit release xs d
  charged : Metered v (fees ∘ Prod.snd) (v.pulses.placeAt g) (v.pulses.cursor g release xs)

/-- Retain the ordinary machine on every wall tick. Only the new
    activity ledger needs the controller to leave capacity idle. -/
theorem quench (ok : g.Valid) (instant : ∀ x, Cadence.Instant (g.jobs x))
    (fund : ∀ u i, g.supply u i ≤ limit u (v.pulses.atTick i))
    (len : ∀ x, (g.jobs x).length = (fees x).length)
    (peak : ∀ ts, Bucket.Peak T (bills (fees ∘ Prod.snd) g.atSlot (g.bookings ts xs)))
    (sorted : Ordered release xs) (time : v.pulses.floor g release xs + g.lag ≤ v.pulses.count d) :
    g.Regulated limit fees v release xs d := by
  refine ⟨Cadence.serveAt fund ok instant sorted time,?_⟩
  refine Metered.warp ?_ (peak (v.pulses.count ∘ release)) v
  intro x mem
  exact ((ok.complete _ xs).localFit x mem).length.trans (len _)

omit [DecidableEq R] in
theorem idle (v : Refill T) (g : Stage X R) (one : g.width = 1) (xs : List X) :
    v.pulses.floor g (fun _ => 0) xs = demand g.cost xs := by
  unfold Cadence.floor target bound
  change (finish g.width (fun _ => 0) g.cost 0 xs + _)/g.width = _
  rw [emptyStart,one];simp

end Service.Stage
end Accelerando.Joint
