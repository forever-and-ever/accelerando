import Accelerando.Schedule.Balance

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

def From (a : Nat) (p : Plan R) := ∀ s ∈ p, a ≤ s.start

theorem sub_flat {xs ys : List X} (le : xs.Sublist ys) (f : X → List Y) :
    (xs.flatMap f).Sublist (ys.flatMap f) := by
  induction le with
  | slnil => exact .slnil
  | cons x _ ih => exact ih.trans (List.sublist_append_right (f x) _)
  | cons_cons x _ ih => exact List.Sublist.append (List.Sublist.refl _) ih

variable [DecidableEq R] {cap : Supply R} {r : R} {p : Plan R} {d a lag : Nat}

/-- Remove the common release from an absolute reservation table. -/
theorem room (early : From a p) (done : Done p d) (clear : Clearance r lag p)
    (ok : Fits cap (footprint .single p)) (rate : ∀ t, cap r t ≤ w) :
    demand (meter r) p ≤ (d-lag-a)*w := by
  let undo := fun s : Slot R => {s with start := s.start-a}
  let q := p.map undo
  have recover : q.map (Slot.delay a) = p := by
    unfold q
    rw [List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id ..)
    intro s hs
    simp [undo,Slot.delay,Nat.add_sub_of_le (early s hs)]
  let reduced : Supply R := fun u t => cap u (a+t)
  have paid : Fits reduced (footprint .single q) := by
    intro u t
    have hit := ok u (a+t)
    change Pays.invoice p u _ ≤ _ at hit
    rw [← recover,Pays.translate] at hit
    simpa [Pays.shift,Pays.invoice,reduced] using hit
  have before : Done q (d-a) := by
    intro s hs
    obtain ⟨v,mem,rfl⟩ := List.mem_map.mp hs
    have lo := early _ mem
    have hi := done _ mem
    change v.start-a+v.route.duration ≤ _
    unfold Slot.finish at hi
    omega
  have same : Clearance r lag q := by
    intro s hs
    obtain ⟨v,mem,rfl⟩ := List.mem_map.mp hs
    exact clear v mem
  have equal : demand (meter r) p = demand (meter r) q := by
    unfold q demand
    rw [List.map_map]
    rfl
  rw [equal]
  have bound := same.volume (fun t => rate (a+t)) paid before
  rw [show d-lag-a = d-a-lag by omega]
  exact bound

variable {jobs : X → List (Job R)} {plan : X → Plan R} {xs : List X}

/-- The suffix cut. A rival can reorder every job of every request,
    including requests later than the prefix being priced. -/
theorem floor (unit : R) (ok : Batch cap jobs plan xs d) (rate : ∀ t, cap unit t ≤ w)
    (sorted : Ordered release xs) (early : ∀ x ∈ xs, From (release x) (plan x))
    (trail : ∀ x ∈ xs, ∀ j ∈ jobs x, Trails unit lag j)
    (owed : ∀ x ∈ xs, 0 < charge x ∧ charge x ≤ demand (meter unit) (plan x)) :
    finish w release charge 0 xs ≤ (d-lag)*w := by
  have sub (ys : List X) (le : ys.Sublist xs) (t : Nat) (lo : ∀ x ∈ ys, t ≤ release x) :
      demand charge ys ≤ (d-lag-t)*w := by
    have path : (ys.flatMap plan).Sublist (xs.flatMap plan) := sub_flat le _
    have before : Done (ys.flatMap plan) d := fun _ h => ok.done _ (path.subset h)
    have after : From t (ys.flatMap plan) := by
      intro s mem
      obtain ⟨x,hx,took⟩ := List.mem_flatMap.mp mem
      exact Nat.le_trans (lo x hx) (early x (le.subset hx) s took)
    have clear : Clearance unit lag (ys.flatMap plan) := by
      intro s mem
      obtain ⟨x,hx,took⟩ := List.mem_flatMap.mp mem
      exact (ok.localFit x (le.subset hx)).clearance (trail x (le.subset hx)) s took
    have volume := room w after before clear (ok.pooled.thin (footprint_sublist path _)) rate
    rw [demand_bind] at volume
    exact Nat.le_trans (demand_mono fun x h => (owed x (le.subset h)).2) volume
  apply shape
  · simpa using sub xs (List.Sublist.refl _) 0 (fun _ _ => Nat.zero_le _)
  intro u x v e
  have sy : (x::v).Sublist xs := e.symm ▸ List.sublist_append_right u (x::v)
  have last : ∀ y ∈ v, release x ≤ release y :=
    (List.pairwise_cons.mp (sorted.sublist sy)).1
  have cut := sub (x::v) sy (release x) (List.forall_mem_cons.mpr ⟨Nat.le_refl _,last⟩)
  have pos := (owed x (sy.subset List.mem_cons_self)).1
  change charge x + demand charge v ≤ _ at cut
  have live : release x ≤ d-lag := by
    by_cases h : release x ≤ d-lag
    · exact h
    rw [Nat.sub_eq_zero_of_le (by omega)] at cut
    simp at cut
    omega
  rw [Nat.sub_mul] at cut
  have left := Nat.mul_le_mul_right w live
  change _ + (charge x + demand charge v) ≤ _
  omega

end Service
end Accelerando.Joint
