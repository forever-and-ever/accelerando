import Accelerando.Schedule.Runway
import Accelerando.Schedule.Shadow
import Accelerando.Schedule.Quench

namespace Accelerando.Joint

/-- Forget instruction identity after proving a mandatory bill per call.
    Retain the actual issue times, placement and common credit account.
    Calls may choose different plans and even different job graphs. -/
structure Offer {R : Type} [DecidableEq R] {peak : Nat}
    (cap : Supply R) (v : Refill peak) (work n d : Nat) where
  Label : Type
  xs : List Label
  jobs : Label → List (Job R)
  plan : Label → Plan R
  fees : Label → List Nat
  count : xs.length = n
  fit : Batch cap jobs plan xs d
  paid : Metered v fees plan xs
  floor : ∀ i ∈ xs, work ≤ (fees i).sum

variable {K R : Type} [DecidableEq K] [DecidableEq R]
  {peak n d work : Nat} {v : Refill peak} {cap : Supply R}

omit [DecidableEq K] in
theorem Offer.bound (x : Offer cap v work n d) :
    n*work ≤ v.credit d + (peak-1) := by
  have paid := x.paid.credit (a:=0) x.fit (fun _ _ _ _ => Nat.zero_le _)
  rw [v.zero,Nat.sub_zero] at paid
  have h : demand (fun _ => work) x.xs ≤ _ := Nat.le_trans (demand_mono x.floor) paid
  simpa [demand,List.map_const',x.count] using h

namespace Scoreboard.Runway

/-- A shadow price is a proof device: it only needs to equal the
    witness fees. Competitors can have different tariffs. -/
structure Fired (w : Runway K R) (limit : Supply R) (bill : List Nat) (peak : Nat) : Prop where
  valid : w.Valid
  room : ∀ u a b, w.capacity u a ≤ limit u b
  instant : Cadence.Instant (jobs w.code)
  size : (jobs w.code).length = bill.length
  exactCost : bill.sum = w.interval*peak
  funded : ∃ p : Shadow R, w.code.flatMap (Shadow.menu p) = bill ∧
    ∀ t, Shadow.quote p (fun u => w.capacity u t) ≤ peak

variable {w : Runway K R} {bill : List Nat}

def FiredRun (w : Runway K R) (cap : Supply R) (bill : List Nat)
    (v : Refill peak) (n d : Nat) :=
  w.stage.Regulated cap (fun _ => bill) v (fun _ => 0) (List.replicate n 0) d

theorem Fired.ignite (h : w.Fired cap bill peak) (v : Refill peak) (n : Nat) :
    w.FiredRun cap bill v n (v.pulses.endAt (n*w.interval + w.drain)) := by
  apply Service.Stage.quench h.valid.book (fun _ => h.instant)
    (fun u i => h.room u i _) (fun _ => h.size)
  · intro ts
    obtain ⟨p,ident,paid⟩ := h.funded
    refine Shadow.fund (q:=p) ?_ (h.valid.book.complete ts _).pooled paid
    intro q _
    change bill = Shadow.rates p (plan (w.place q.1))
    rw [← ident,← (h.valid.2 q.1).choose_spec.path,Shadow.attach]
  · exact List.pairwise_of_forall (fun _ _ => Nat.le_refl _)
  rw [Service.Stage.idle _ _ (show w.stage.width = 1 from rfl)]
  have eq : demand w.stage.cost (List.replicate n 0) = n*w.interval := by
    simp [demand,List.sum_replicate_nat,w.charge]
  rw [eq]
  exact v.pulses.deadline.mp (Nat.le_refl _)

/-- The conserved quantity is work, not the placement of idle ticks.
    A single shadow price gives the exact slope at every slower refill. -/
theorem Fired.optimal (h : w.Fired cap bill peak) {rate : Nat}
    (lo : 0 < rate) (hi : rate ≤ peak) :
    let fuel := Refill.constant lo hi
    Slope (w.FiredRun cap bill fuel)
      (fun n d => Nonempty (Offer cap fuel (w.interval*peak) n d))
      (w.interval*peak) rate (w.drain*peak) (peak-1) := by
  refine ⟨lo,?_,?_,?_⟩
  · intro n
    refine ⟨_,h.ignite _ n,?_⟩
    rw [← Nat.mul_assoc]
    exact Refill.response lo hi _ _
  · intro n d ran
    have count := congrArg List.length
      (Service.origins (a:=0) w.stage.width ((Refill.constant lo hi).pulses.count ∘ fun _ => 0)
        w.stage.cost (List.replicate n 0))
    rw [List.length_map,List.length_replicate] at count
    exact ⟨⟨_,_,_,_,_,count,ran.done.legal,ran.charged,fun _ _ => Nat.le_of_eq h.exactCost.symm⟩⟩
  rintro n d ⟨bid⟩
  exact bid.bound

end Scoreboard.Runway
end Accelerando.Joint
