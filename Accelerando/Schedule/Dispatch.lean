import Accelerando.Schedule.Convoy

namespace Accelerando.Joint

open Scoreboard

/-- A transcript through the current opening. Issue and retirement
    are specified in local time, not future wall time. -/
structure Dispatch (G R : Type) where
  progress : Nat
  live : Bool
  renamed : Tile G R
  tape : Station.Tape Nat G R
  send : Nat → Prop
  next : Bool

namespace Dispatch
variable {G R : Type}

def record (score : Score G R) (xs : Station.Tape Nat G R) (gap n t : Nat) : Dispatch G R :=
  let p := score.clock.count (t+1)
  let xs' := score.tile.filter (fun b => decide (b.enter < p))
  ⟨p,score.clock.live t,xs',xs.take xs'.length,fun j => j < n ∧ (j+1)*gap = t,decide (n*gap ≤ t)⟩

def After (edge : Nat) (xs : Tile G R) := ∀ b ∈ xs, edge ≤ b.enter

theorem After.append {a : Nat} {x y : Tile G R} (l : After a x) (r : After a y) :
    After a (x++y) := fun b mb => (List.mem_append.mp mb).elim (l b) (r b)

theorem After.reel (z : Tile G R) (p a t n : Nat) (h : t ≤ a) :
    After t (Scoreboard.reel z p a n) := by
  induction n generalizing a with
  | zero => intro b mb; simp [Scoreboard.reel] at mb
  | succ n ih =>
    rw [Scoreboard.reel]
    apply After.append _ (ih _ (by omega))
    intro b mb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp mb
    exact Nat.le_trans h (Nat.le_add_right ..)

theorem reel_split (z : Tile G R) (p a m n : Nat) :
    reel z p a (m+n) = reel z p a m ++ reel z p (a+p*m) n := by
  induction m generalizing a with
  | zero => simp [reel]
  | succ m ih =>
    rw [Nat.succ_add,reel,reel,ih,List.append_assoc,Nat.mul_succ,
      show a+p+p*m = a+(p*m+p) by omega]

private theorem together {a b : Cadence} {cut u t : Nat} (left : u ≤ a.atTick cut)
    (right : u ≤ b.atTick cut) (agree : ∀ j, j < cut → a.atTick j = b.atTick j)
    (lt : t < u) : a.count (t+1) = b.count (t+1) ∧ a.count (t+1) ≤ cut := by
  have x := a.released.mpr (show t+1 ≤ a.atTick cut by omega)
  have y := b.released.mpr (show t+1 ≤ b.atTick cut by omega)
  refine ⟨?_,x⟩
  apply Nat.le_antisymm
  · apply a.released.mpr
    by_cases h : b.count (t+1) < cut
    · rw [agree _ h]; exact b.ready _
    rw [show b.count (t+1) = cut by omega]; omega
  apply b.released.mpr
  by_cases h : a.count (t+1) < cut
  · rw [← agree _ h]; exact a.ready _
  rw [show a.count (t+1) = cut by omega]; omega

def Linked (a b : Cadence) (t cut : Nat) :=
  a.count (t+1) = b.count (t+1) ∧ a.count (t+1) ≤ cut ∧ a.live t = b.live t

theorem lockstep {a b : Cadence} {cut u t : Nat} (left : u ≤ a.atTick cut)
    (right : u ≤ b.atTick cut) (agree : ∀ j, j < cut → a.atTick j = b.atTick j)
    (lt : t < u) : Linked a b t cut := by
  obtain ⟨same,le⟩ := together left right agree lt
  have prev : a.count t = b.count t := by
    cases t with
    | zero => rfl
    | succ t => exact (together left right agree (by omega)).1
  refine ⟨same,le,?_⟩
  rw [a.unit,b.unit,prev] at same
  cases h : a.live t <;> cases f : b.live t <;> simp [h,f] at same ⊢

private theorem clip {xs tail : Tile G R} {i j : Nat}
    (le : i ≤ j) (after : After j tail) :
    (xs++tail).filter (fun b => decide (b.enter < i)) =
      xs.filter (fun b => decide (b.enter < i)) := by
  have h : tail.filter (fun b => decide (b.enter < i)) = [] :=
    List.filter_eq_nil_iff.mpr fun b hb => by have := after b hb; simp; omega
  rw [List.filter_append,h,List.append_nil]

theorem common {a b : Score G R} {x l r : Station.Tape Nat G R}
    {z side other : Tile G R} {gap n m cut t : Nat}
    (entry : a.tile = z++side) (alt : b.tile = z++other)
    (len : z.length = x.length) (later : After cut side) (longer : After cut other)
    (same : Linked a.clock b.clock t cut)
    (early : t < n*gap) (also : t < m*gap) :
    record a (x++l) gap n t = record b (x++r) gap m t := by
  have fire : (fun j => j < n ∧ (j+1)*gap = t) = fun j => j < m ∧ (j+1)*gap = t := by
    funext j
    apply propext
    by_cases h : (j+1)*gap = t
    · rw [← h] at early also
      have := Nat.lt_of_mul_lt_mul_right early
      have := Nat.lt_of_mul_lt_mul_right also
      simp [h,show j < n by omega,show j < m by omega]
    simp [h]
  have size : (z.filter (fun u => decide (u.enter < a.clock.count (t+1)))).length ≤ x.length :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq len)
  simp only [record,entry,alt,← same.1,clip same.2.1 later,clip same.2.1 longer,
    same.2.2,fire,
    show ¬ n*gap ≤ t by omega,show ¬ m*gap ≤ t by omega,List.take_append_of_le_length size]

end Dispatch
end Accelerando.Joint
