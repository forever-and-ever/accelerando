import Accelerando.Results.Crucible.Line

namespace Accelerando.Crucible
open Joint V3.Conveyor
open Widen (contract)
open AArch64.Tile (Entry)

variable {K : Type}

/-- Every admitted program has at least one such run. A competing
    schedule is free to select the most favorable one. -/
def Eligible (r : Request) (path : List (Stamped K)) :=
  ∃ (f : Behavior Entry (List (Stamped K))) (u : Entry),
    Accounts r.slice f ∧ Implements f (contract r.slice) ∧
    f.returns (hostile r.slice) u path

theorem enter (r : Request) {f : Behavior Entry (List (Stamped K))}
    (paid : Accounts r.slice f) (right : Implements f (contract r.slice)) :
    ∃ path u, f.returns (hostile r.slice) u path ∧ Eligible r path := by
  obtain ⟨u,path,z⟩ := (right.total _ (legal r.slice)).2
  exact ⟨path,u,z,f,u,paid,right,z⟩

theorem included (r : Request) : Eligible r r.path := by
  obtain ⟨u,_,ran⟩ := ((correct r.fit).total _ (legal r.slice)).2
  cases (correct r.fit).only (legal r.slice) ran
  exact ⟨_,u,admitted r.fit,(correct r.fit).toImplements,ran⟩

theorem structural (r : Request) {ops : List (Stamped K)} (ok : Eligible r ops)
    [DecidableEq K] {w : Nat} {plans : Train Port}
    (fit : Repeats supply (tickets ops) w plans) : plans.length * r.cycles ≤ w := by
  obtain ⟨_,_,h,f,z⟩ := ok
  have volume := (invoice h f (legal r.slice) (rich r.fit.toPacked) z).stores
  have b := fit.capacity .write 2 r.slice.units (fun _ => Nat.le_refl _)
    (fun s m => Nat.le_trans volume (V3.Conveyor.work (fit.copies s m)))
  rw [r.price,Nat.mul_comm 2,← Nat.mul_assoc] at b
  omega

theorem activityFloor (p : Tariff) (r : Request) {ops : List (Stamped K)} (ok : Eligible r ops) :
    r.cycles*p.peak + demand Stamped.single ops*p.single ≤ (fees p ops).sum := by
  obtain ⟨_,_,h,f,z⟩ := ok
  have b := cost p h f (legal r.slice) (rich r.fit.toPacked) z
  rw [r.price,Nat.mul_comm 2,Nat.mul_assoc] at b
  exact b

/-- Any identifier and temporary name types. Implementations, allowed
    paths and assignments may all change *between* invocations. -/
structure Offer (p : Tariff) (v : Refill p.peak) (requests : List Request) (d : Nat) where
  Key : Type
  names : DecidableEq Key
  Label : Type
  xs : List Label
  view : Label → Request
  commands : Label → List (Stamped Key)
  issue : Label → Plan Port
  same : xs.map view = requests
  eligible : ∀ y ∈ xs, Eligible (view y) (commands y)
  after : ∀ y ∈ xs, Service.From (view y).tick (issue y)
  run : Batch supply ((@tickets Key names) ∘ commands) issue xs d
  pay : Metered v (fees p ∘ commands) issue xs

variable {p : Tariff} {v : Refill p.peak} {rs : List Request} {d : Nat}

private theorem booked {a : Nat} (xs : List Request) (release : Request → Nat) :
    (Service.book line.width release line.cost a xs).map Prod.snd = xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [Service.book,List.map_cons,ih]

theorem compete (ready : line.Regulated supply (amounts p) v Request.tick rs d) :
    Nonempty (Offer p v rs d) := by
  refine ⟨⟨AArch64.Stencil.Reg,inferInstance,Nat × Request,v.pulses.cursor line Request.tick rs,
    Prod.snd,Request.path ∘ Prod.snd,v.pulses.placeAt line,booked _ _,
    fun _ _ => included _,ready.done.available,ready.done.legal,ready.charged⟩⟩

theorem Offer.work (q : Offer p v rs d) (y) (m : y ∈ q.xs) :
    (q.view y).cycles*p.peak ≤ (fees p (q.commands y)).sum :=
  Nat.le_trans (Nat.le_add_right ..) (activityFloor p _ (q.eligible y m))

theorem Offer.floor (q : Offer p v rs d) :
    demand Request.cycles rs * p.peak ≤ v.credit d + (p.peak-1) := by
  have h := q.pay.budget (units:=Request.cycles ∘ q.view) (a:=0) q.run
    (fun _ _ _ _ => Nat.zero_le _) q.work
  rw [v.zero,Nat.sub_zero] at h
  rw [← q.same,demand,List.map_map]
  exact h

theorem Offer.lower (q : Offer p v rs d) : demand Request.cycles rs ≤ v.pulses.count d :=
  v.finish q.floor

theorem Offer.prefix (q : Offer p v rs d) (sorted : Service.Ordered Request.tick rs) :
    v.pulses.floor line Request.tick rs ≤ v.pulses.count d + 1 := by
  rw [← q.same] at sorted ⊢
  have order : Service.Ordered (Request.tick ∘ q.view) q.xs := by
    rw [Service.Ordered,List.pairwise_map] at sorted
    exact sorted
  have b := q.pay.released (units:=Request.cycles ∘ q.view) q.run order q.after
    (fun y m => ⟨(q.view y).positive,q.work y m⟩)
  simp only [Cadence.floor,Service.Stage.target,Service.Stage.bound,Service.map]
  change (Service.finish 1 _ _ 0 _ + (1-1))/1 ≤ _
  rw [Nat.sub_self,Nat.add_zero,Nat.div_one]
  exact b

theorem catchup (q : Offer p v rs d) (sorted : Service.Ordered Request.tick rs)
    {more : Nat} (credit : v.pulses.count d + 10 ≤ v.pulses.count (d+more)) :
    line.Regulated supply (amounts p) v Request.tick rs (d+more) :=
  regulate p v _ sorted (Nat.le_trans (Nat.add_le_add_right (q.prefix sorted) 9) credit)

end Accelerando.Crucible
