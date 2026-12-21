import Accelerando.Schedule.Governor
import Accelerando.Schedule.Quarters

namespace Accelerando.Joint

variable {R G : Type} {p : Pool} {r w : Nat → Nat} {n : Nat}

/- Observer inputs are releases and a single bit per wall tick.
    A closed tick does not run any part of the controller. -/
namespace Clutch

def advance (signal : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => advance signal i + (signal i).toNat

def drive (m : Marshal p R) (signal : Nat → Bool) : Marshal p R := fun t view i =>
  if signal t then
    let localView := fun j => (view j).map (Prod.map (advance signal) id)
    m (advance signal t) localView i
  else ([],[])

theorem cause (m : Marshal p R) {a b : Nat → Bool} {t : Nat}
    (past : ∀ i, i ≤ t → a i = b i) :
    drive m a t (notice r w n t) = drive m b t (notice r w n t) := by
  have same (i : Nat) (le : i ≤ t) : advance a i = advance b i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [advance,advance,ih (by omega),past i (by omega)]
  have eq : (fun j => (notice r w n t j).map (Prod.map (advance a) id)) =
      fun j => (notice r w n t j).map (Prod.map (advance b) id) := by
    funext j; unfold notice
    split
    · next h => simp [same _ h.2]
    rfl
  unfold drive
  simp only [past _ (Nat.le_refl _),same t (Nat.le_refl _),eq]

variable (c : Cadence)

def move (x : p.Fill) : p.Fill := { x with start := c.atTick x.start }

theorem ticks : advance c.live = c.count := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih => rw [advance,ih,← c.unit]

theorem work (t : Nat) (z : Plan R) (q : Nat) (f : Nat → p.Fill) :
    orders t (z.map c.warp) q (move c ∘ f) =
      if c.live t then orders (c.count t) z q f else ([],[]) := by
  have group : ∀ xs : List Nat,
      (xs.filterMap fun j => if (move c (f j)).start = t then some (j,(f j).lane) else none) =
      if c.live t then xs.filterMap (fun j =>
        if (f j).start = c.count t then some (j,(f j).lane) else none) else [] := by
    intro xs
    induction xs with
    | nil => simp
    | cons j xs ih =>
      rw [List.filterMap_cons,ih]
      cases h : c.live t <;> simp [move,c.atLive,h,List.filterMap_cons]
  unfold orders
  rw [c.choose]
  change (_, (List.range q).filterMap fun j =>
    if (move c (f j)).start = t then some (j,(f j).lane) else none) = _
  rw [group]
  split <;> rfl

theorem follows {m : Marshal p R} {plan : Nat → Plan R} {f : Pool.Key → p.Fill}
    (ok : Directs m (c.count ∘ r) w n plan f) :
    Directs (drive m c.live) r w n (fun i => (plan i).map c.warp) (move c ∘ f) := by
  intro t i
  unfold drive
  simp only [ticks]
  by_cases h : c.live t = true
  · rw [if_pos h]
    have view : (fun j => (notice r w n t j).map (Prod.map c.count id)) =
        notice (c.count ∘ r) w n (c.count t) := by
      funext j
      have time : c.count (r j) ≤ c.count t ↔ r j ≤ t := by
        rw [c.released,of_decide_eq_true h]
      simp only [notice,Function.comp_apply,time]
      split <;> rfl
    rw [view,ok]
    split
    · simpa only [Function.comp_def,if_pos h] using (work c t (plan i) (w i) (fun j => f (i,j))).symm
    rfl
  rw [if_neg h]
  split
  · simpa only [Function.comp_def,if_neg h] using (work c t (plan i) (w i) (fun j => f (i,j))).symm
  rfl

end Clutch
end Accelerando.Joint
