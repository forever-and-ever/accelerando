import Accelerando.Schedule.Service
import Accelerando.Schedule.Policy

namespace Accelerando.Joint.Service
open Controller

/-- One ticket buys a conveyor segment. No two tickets are promised
    the same slots, even when requests arrive simultaneously. -/
structure Stage (X R : Type) where
  width : Nat
  lag : Nat
  supply : Supply R
  rail : Rail R
  jobs : X → List (Job R)
  enroll : X → Rail.Ticket R

namespace Stage
variable {X R : Type} (g : Stage X R) (atTime : X → Nat)

def cost (x : X) := (g.enroll x).count

def bookings (xs : List X) := book g.width atTime g.cost 0 xs
def bound (xs : List X) := finish g.width atTime g.cost 0 xs

def atSlot (i : Nat × X) := (g.enroll i.2).place i.1

def plan (a : Nat) (xs : List X) :=
  (book g.width atTime g.cost a xs).flatMap g.atSlot

def runs (xs : List X) := g.plan atTime 0 xs

def ready (xs : List X) (t : Nat) := xs.takeWhile fun x => decide (atTime x ≤ t)

def controller : Controller (List X) Nat R where
  initial := 0
  step t xs := (t+1,decisions (g.runs atTime xs) t)

variable [DecidableEq R]

structure Valid : Prop where
  positive : 0 < g.width
  valid : g.rail.Valid g.supply g.width 1
  charged : ∀ x, g.rail.Honored (g.enroll x)
  legal : ∀ x a, placed .single (g.jobs x) ((g.enroll x).place a)
  starts : ∀ x a, From (a/g.width) ((g.enroll x).place a)
  ends : ∀ x a, Done ((g.enroll x).place a) ((a + g.cost x + (g.width-1))/g.width + g.lag)

variable {g} {atTime} {xs : List X} {a : Nat}

theorem Valid.pay (ok : g.Valid) (a : Nat) (xs : List X) :
    Under (g.plan atTime a xs)
      (g.rail.segment a (finish g.width atTime g.cost a xs - a)) := by
  induction xs generalizing a with
  | nil =>
    rw [finish,Nat.sub_self]
    exact Under.refl []
  | cons x xs ih =>
    let b := beginAt g.width atTime a x
    let c := b + g.cost x
    let d := finish g.width atTime g.cost c xs
    have lo : a ≤ b := Nat.le_max_left ..
    have hi : c ≤ d := endAfter ..
    change Under ((g.enroll x).place b ++ g.plan atTime c xs) (g.rail.segment a (d-a))
    rw [show d-a = b-a + (g.cost x + (d-c)) by unfold c at *; omega,
      Rail.split,Nat.add_sub_of_le lo,Rail.split]
    exact ((ok.charged x b).append (ih c)).trans (Under.thin (List.sublist_append_right _ _))

theorem Valid.started (ok : g.Valid) {p : Nat × X}
    (mem : p ∈ book g.width atTime g.cost a xs) :
    From (atTime p.2) (g.atSlot p) := by
  have time := (booked _ _ _ mem).1
  exact fun _ slot => Nat.le_trans ((Nat.le_div_iff_mul_le ok.positive).mpr time)
    (ok.starts p.2 p.1 _ slot)

theorem Valid.complete (ok : g.Valid) (atTime : X → Nat) (xs : List X) :
    Batch g.supply (g.jobs ∘ Prod.snd) g.atSlot (g.bookings atTime xs)
      ((g.bound atTime xs + (g.width-1))/g.width + g.lag) := by
  have room : g.bound atTime xs ≤ (g.bound atTime xs + 1) * g.width :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ ok.positive)
  have paid := ok.pay (atTime := atTime) 0 xs
  rw [Nat.sub_zero] at paid
  have pool : Fits g.supply (footprint .single ((g.bookings atTime xs).flatMap g.atSlot)) :=
    Fits.unfold (Nat.mul_pos (by omega) ok.valid.positive) ok.valid.fixed
      (ok.valid.fold paid room)
  refine ⟨?_,pool,?_⟩
  · intro p hp
    refine ⟨by decide,ok.legal p.2 p.1,pool.thin (footprint_sublist ?_ _)⟩
    rw [List.flatMap_def]
    exact List.sublist_flatten_of_mem (List.mem_map_of_mem hp)
  intro s hs
  obtain ⟨p,hp,slot⟩ := List.mem_flatMap.mp hs
  have bound := (booked _ _ _ hp).2
  exact Nat.le_trans (ok.ends p.2 p.1 _ slot)
    (Nat.add_le_add_right (Nat.div_le_div_right (Nat.add_le_add_right bound _)) _)

omit [DecidableEq R] in
private theorem future {a b : Plan R} {t : Nat} (later : From (t+1) b) :
    decisions (a ++ b) t = decisions a t := by
  rw [decisions,List.zipIdx_append,List.filterMap_append,decisions]
  suffices h : (b.zipIdx (0+a.length)).filterMap (fun p =>
      if p.1.start = t then some (p.2,p.1.route) else none) = [] by
    rw [h,List.append_nil]
  apply List.filterMap_eq_nil_iff.mpr
  intro p mem
  have lo := later p.1 (by simpa using List.mem_map_of_mem (f := Prod.fst) mem)
  simp [show p.1.start ≠ t by omega]

/-- Assignments for any released prefix are permanent. The policy's
    counter is a clock, not a hint about the remaining stream. -/
theorem Valid.follows (ok : g.Valid) (order : Ordered atTime xs) :
    (g.controller atTime).follows (ready atTime) xs (g.runs atTime xs) := by
  intro t
  have clock : (g.controller atTime).state (ready atTime xs) t = t := by
    induction t with
    | zero => rfl
    | succ t ih => rw [state,ih]; rfl
  rw [issue,clock]
  change decisions (g.plan atTime 0 xs) t =
    decisions (g.plan atTime 0 (ready atTime xs t)) t
  suffices ∀ a ys, Ordered atTime ys →
      decisions (g.plan atTime a ys) t =
      decisions (g.plan atTime a (ready atTime ys t)) t from this 0 xs order
  intro a ys good
  let past := ready atTime ys t
  let rest := ys.dropWhile fun x => decide (atTime x ≤ t)
  have full : past ++ rest = ys := List.takeWhile_append_dropWhile ..
  have late : ∀ x ∈ rest, t < atTime x := by
    unfold rest
    clear past full
    induction ys with
    | nil => simp
    | cons x ys ih =>
      obtain ⟨before,sorted⟩ := List.pairwise_cons.mp good
      by_cases h : atTime x ≤ t
      · simpa [h] using ih sorted
      simp only [List.dropWhile_cons,decide_eq_true_eq,h,if_false,List.forall_mem_cons]
      exact ⟨by omega,fun y hy => Nat.lt_of_lt_of_le (by omega) (before y hy)⟩
  unfold plan
  conv => lhs; rw [← full,join,List.flatMap_append]
  apply future
  intro s hs
  obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp hs
  have included (a : Nat) (us : List X) :
      p ∈ book g.width atTime g.cost a us → p.2 ∈ us := by
    induction us generalizing a with
    | nil => simp [book]
    | cons u us ih =>
      rw [book,List.mem_cons]
      rintro (rfl|more)
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (ih _ more)
  exact Nat.le_trans (late _ (included _ _ hp)) (ok.started hp _ mem)

end Stage
end Accelerando.Joint.Service
