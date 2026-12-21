import Accelerando.Schedule.Bucket

namespace Accelerando.Joint
open Service Bucket
variable {X R : Type} {T : Nat} {v : Refill T}

def bills (fees : X → List Nat) (plans : X → Plan R) (xs : List X) :=
  xs.flatMap fun x => Bucket.bill (fees x) (plans x)

/-- A charge at every job start, possibly zero. Never truncate
    a zip and thereby drop a rival's final payments. -/
structure Metered (v : Refill T) (fees : X → List Nat) (plan : X → Plan R) (xs : List X) : Prop where
  lengths : ∀ x ∈ xs, (plan x).length = (fees x).length
  within : Bucket.Legal v (bills fees plan xs)

variable {fees : X → List Nat} {plan : X → Plan R} {xs : List X} {a d : Nat}

theorem Metered.thin (paid : Metered v fees plan xs) {ys : List X} (le : ys.Sublist xs) :
    Metered v fees plan ys :=
  ⟨fun y m => paid.lengths y (le.subset m),paid.within.thin (sub_flat le _)⟩

theorem Metered.warp (same : ∀ x ∈ xs, (plan x).length = (fees x).length)
    (peak : Peak T (bills fees plan xs)) (v : Refill T) :
    Metered v fees (fun x => (plan x).map v.pulses.warp) xs := by
  refine ⟨fun x mem => by rw [List.length_map,same x mem],?_⟩
  simp only [bills,Bucket.bill.move,← List.map_flatMap]
  exact peak.warp v

variable [DecidableEq R] {cap : Supply R} {jobs : X → List (Job R)}

theorem Metered.credit (paid : Metered v fees plan xs)
    (run : Batch cap jobs plan xs d) (start : ∀ x ∈ xs, From a (plan x)) :
    demand (fun x => (fees x).sum) xs ≤ v.credit d - v.credit a + (T-1) := by
  have ready (u) (m : u ∈ bills fees plan xs) : a ≤ u.tick ∧ u.tick < d := by
    obtain ⟨x,hx,pos⟩ := List.mem_flatMap.mp m
    obtain ⟨s,hs,eq⟩ := Bucket.bill.mem pos
    rw [eq]
    refine ⟨start x hx _ hs,?_⟩
    have finish := run.done s (List.mem_flatMap.mpr ⟨_,hx,hs⟩)
    obtain ⟨i,e⟩ := List.mem_iff_getElem?.mp hs
    obtain ⟨j,_,ok,_⟩ := (run.localFit x hx).slot e
    have := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).2.2
    unfold Slot.finish at finish
    omega
  refine Nat.le_trans ?_ (paid.within.window (fun u m => (ready u m).1) (fun u m => (ready u m).2))
  unfold total bills
  rw [demand_bind]
  apply demand_mono
  intro x m
  exact Nat.le_of_eq (Bucket.bill.totalCost (paid.lengths x m)).symm

theorem Metered.budget {price : Nat} (paid : Metered v fees plan xs)
    (run : Batch cap jobs plan xs d) (start : ∀ x ∈ xs, From a (plan x))
    {units : X → Nat} (each : ∀ x ∈ xs, units x * price ≤ (fees x).sum) :
    demand units xs * price ≤ v.credit d - v.credit a + (T-1) := by
  refine Nat.le_trans ?_ (paid.credit run start)
  have expand (ys : List X) : demand units ys * price = demand (fun x => units x*price) ys := by
    induction ys with
    | nil => simp [demand]
    | cons x ys ih =>
      simp only [demand,List.map_cons,List.sum_cons,Nat.add_mul] at ih ⊢
      rw [ih]
  rw [expand]
  exact demand_mono each

theorem Metered.backlog (paid : Metered v fees plan xs)
    (run : Batch cap jobs plan xs d)
    {units : X → Nat} (each : ∀ x ∈ xs, units x*T ≤ (fees x).sum) :
    demand units xs ≤ v.pulses.count d := by
  have lo := paid.budget (a:=0) run (fun _ _ _ _ => Nat.zero_le _) each
  rw [v.zero,Nat.sub_zero] at lo
  exact v.finish lo

/-- The price of rounding at a restart is at most one opening,
    even if the queue has drained and restarted millions of times. -/
theorem Metered.released (paid : Metered v fees plan xs)
    (run : Batch cap jobs plan xs d) {release units : X → Nat}
    (sorted : Ordered release xs)
    (start : ∀ x ∈ xs, From (release x) (plan x))
    (each : ∀ x ∈ xs, 0 < units x ∧ units x*T ≤ (fees x).sum) :
    finish 1 (v.pulses.count ∘ release) units 0 xs ≤ v.pulses.count d + 1 := by
  apply shape
  · rw [Nat.zero_add]
    exact Nat.le.step (paid.backlog run fun x m => (each x m).2)
  intro u x w eq
  have sy : (x::w).Sublist xs := eq.symm ▸ List.sublist_append_right u (x::w)
  have cut := run.project sy (t:=d)
    (fun s m => run.done s ((sub_flat sy plan).subset m))
  have earliest : ∀ z ∈ x::w, release x ≤ release z :=
    List.forall_mem_cons.mpr ⟨Nat.le_refl _,(List.pairwise_cons.mp (sorted.sublist sy)).1⟩
  have lo := (paid.thin sy).budget (units:=units) (a:=release x) cut
    (fun y m s mem => Nat.le_trans (earliest y m) (start y (sy.subset m) s mem))
    (fun y m => (each y (sy.subset m)).2)
  simp only [Nat.mul_one,Function.comp_apply]
  apply v.restart lo
  apply Nat.le_of_not_gt
  intro late
  rw [Nat.sub_eq_zero_of_le (v.mono (Nat.le_of_lt late))] at lo
  have nonzero : 0 < demand units (x::w) :=
    Nat.add_pos_left (each x (sy.subset List.mem_cons_self)).1 _
  have : T ≤ demand units (x::w) * T := Nat.le_mul_of_pos_left _ nonzero
  have := v.positive
  omega

end Accelerando.Joint
