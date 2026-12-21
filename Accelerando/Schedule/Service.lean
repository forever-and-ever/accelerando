import Accelerando.Schedule.Balance
import Accelerando.Schedule.Accrual

namespace Accelerando.Joint

/- Sweep over the service slots of a bottleneck. Gaps in the input stream
    are observable, but future arrivals and queue length are not. -/
namespace Service
variable {X Y R : Type} (w : Nat) (release charge : X → Nat)

def beginAt (a : Nat) (x : X) := max a (release x*w)

def finish (a : Nat) : List X → Nat
  | [] => a
  | x::xs => finish (beginAt w release a x + charge x) xs

def book (a : Nat) : List X → List (Nat × X)
  | [] => []
  | x::xs =>
    let b := beginAt w release a x
    (b,x) :: book (b + charge x) xs

def Ordered (xs : List X) := xs.Pairwise fun x y => release x ≤ release y

theorem endAfter (a : Nat) (xs : List X) : a ≤ finish w release charge a xs := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_add_right ..)) (ih _)

theorem origins {a : Nat} (width : Nat) (release charge : X → Nat) (xs : List X) :
    (book width release charge a xs).map Prod.snd = xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [book,List.map_cons,ih]

theorem booked {a : Nat} {xs : List X} {x : Nat × X}
    (mem : x ∈ book w release charge a xs) :
    release x.2*w ≤ x.1 ∧ x.1 + charge x.2 ≤ finish w release charge a xs := by
  induction xs generalizing a with
  | nil => contradiction
  | cons i xs ih =>
    rw [book,List.mem_cons] at mem
    rcases mem with rfl|more
    · exact ⟨Nat.le_max_right ..,endAfter w release charge _ _⟩
    exact ih more

theorem join (a : Nat) (xs ys : List X) :
    book w release charge a (xs ++ ys) = book w release charge a xs ++
      book w release charge (finish w release charge a xs) ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,book,finish,ih]

theorem map (a : Nat) (f : Y → X) (xs : List Y) :
    finish w release charge a (xs.map f) = finish w (release ∘ f) (charge ∘ f) a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem shape {a : Nat} {xs : List X} {d : Nat}
    (add : a + demand charge xs ≤ d)
    (suffix : ∀ u x v, xs = u ++ x::v → release x*w + demand charge (x::v) ≤ d) :
    finish w release charge a xs ≤ d := by
  induction xs generalizing a with
  | nil => simpa [finish,demand] using add
  | cons x xs ih =>
    apply ih
    · have first := suffix [] x xs rfl
      change a + (charge x + demand charge xs) ≤ d at add
      change release x*w + (charge x + demand charge xs) ≤ d at first
      unfold beginAt
      omega
    intro u y v e
    exact suffix (x::u) y v (by rw [e]; rfl)

theorem sub_flat {xs ys : List X} (le : xs.Sublist ys) (f : X → List Y) :
    (xs.flatMap f).Sublist (ys.flatMap f) := by
  induction le with
  | slnil => exact .slnil
  | cons x _ ih => exact ih.trans (List.sublist_append_right (f x) _)
  | cons_cons x _ ih => exact List.Sublist.append (List.Sublist.refl _) ih

variable [DecidableEq R] {cap : Supply R} {r : R} {p : Plan R} {d a lag : Nat}

variable {jobs : X → List (Job R)} {plan : X → Plan R} {xs : List X}

/-- The suffix cut. A rival can reorder every job of every request,
    including requests later than the prefix being priced. -/
theorem crossing (stamp : Nat → Nat) (unit : R)
    (paid : Fits cap (footprint .single (xs.flatMap plan))) (done : Done (xs.flatMap plan) d)
    (rate : ∀ t, stamp t*w + cap unit t ≤ stamp (t+1)*w)
    (sorted : Ordered release xs) (early : ∀ x ∈ xs, From (release x) (plan x))
    (trail : ∀ x ∈ xs, Clearance unit lag (plan x))
    (owed : ∀ x ∈ xs, 0 < charge x ∧ charge x ≤ demand (meter unit) (plan x)) :
    finish w (stamp ∘ release) charge 0 xs ≤ stamp (d-lag)*w := by
  have sub (ys : List X) (le : ys.Sublist xs) (t : Nat) (lo : ∀ x ∈ ys, t ≤ release x) :
      demand charge ys ≤ stamp (d-lag)*w - stamp t*w := by
    have path : (ys.flatMap plan).Sublist (xs.flatMap plan) := sub_flat le _
    have before : Done (ys.flatMap plan) d := fun _ h => done _ (path.subset h)
    have after : From t (ys.flatMap plan) := by
      intro s mem
      obtain ⟨x,hx,took⟩ := List.mem_flatMap.mp mem
      exact Nat.le_trans (lo x hx) (early x (le.subset hx) s took)
    have clear : Clearance unit lag (ys.flatMap plan) := by
      intro s mem
      obtain ⟨x,hx,took⟩ := List.mem_flatMap.mp mem
      exact trail x (le.subset hx) s took
    have volume := room (fun t => stamp t*w) after before clear (paid.thin (footprint_sublist path _)) rate
    rw [demand_bind] at volume
    exact Nat.le_trans (demand_mono fun x h => (owed x (le.subset h)).2) volume
  apply shape
  · have h := sub xs (List.Sublist.refl _) 0 (fun _ _ => Nat.zero_le _)
    omega
  intro u x v e
  have sy : (x::v).Sublist xs := e.symm ▸ List.sublist_append_right u (x::v)
  have last : ∀ y ∈ v, release x ≤ release y :=
    (List.pairwise_cons.mp (sorted.sublist sy)).1
  have cut := sub (x::v) sy (release x) (List.forall_mem_cons.mpr ⟨Nat.le_refl _,last⟩)
  have pos := (owed x (sy.subset List.mem_cons_self)).1
  change charge x + demand charge v ≤ _ at cut
  change stamp (release x)*w + (charge x + demand charge v) ≤ _
  omega

theorem gradient (stamp : Nat → Nat) (unit : R) (ok : Batch cap jobs plan xs d)
    (rate : ∀ t, stamp t*w + cap unit t ≤ stamp (t+1)*w)
    (sorted : Ordered release xs) (early : ∀ x ∈ xs, From (release x) (plan x))
    (trail : ∀ x ∈ xs, ∀ j ∈ jobs x, Trails unit lag j)
    (owed : ∀ x ∈ xs, 0 < charge x ∧ charge x ≤ demand (meter unit) (plan x)) :
    finish w (stamp ∘ release) charge 0 xs ≤ stamp (d-lag)*w := by
  exact crossing w release charge stamp unit ok.pooled ok.done rate sorted early
    (fun x h => (ok.localFit x h).clearance (trail x h)) owed

theorem floor (unit : R) (ok : Batch cap jobs plan xs d) (rate : ∀ t, cap unit t ≤ w)
    (sorted : Ordered release xs) (early : ∀ x ∈ xs, From (release x) (plan x))
    (trail : ∀ x ∈ xs, ∀ j ∈ jobs x, Trails unit lag j)
    (owed : ∀ x ∈ xs, 0 < charge x ∧ charge x ≤ demand (meter unit) (plan x)) :
    finish w release charge 0 xs ≤ (d-lag)*w := by
  apply gradient w release charge id unit ok _ sorted early trail owed
  intro i
  simpa only [id,Nat.succ_mul] using Nat.add_le_add_left (rate i) (i*w)

/-- Use exact nonperiodic capacities, with one unit per slot. -/
theorem varying (unit : R) (ok : Batch cap jobs plan xs d)
    (sorted : Ordered release xs) (early : ∀ x ∈ xs, From (release x) (plan x))
    (trail : ∀ x ∈ xs, ∀ j ∈ jobs x, Trails unit lag j)
    (owed : ∀ x ∈ xs, 0 < charge x ∧ charge x ≤ demand (meter unit) (plan x)) :
    finish 1 (accrual (cap unit) ∘ release) charge 0 xs ≤ accrual (cap unit) (d-lag) := by
  simpa only [Nat.mul_one] using gradient 1 release charge (accrual (cap unit)) unit ok
    (fun t => by simp [accrual]) sorted early trail owed

end Service
end Accelerando.Joint
