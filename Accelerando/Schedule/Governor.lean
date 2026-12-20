import Accelerando.Schedule.Warp

namespace Accelerando.Joint
open Service Service.Stage Controller
variable {R X : Type}

namespace Cadence

/-- The observer need only reveal a single current bit on top of the
    ordinary release prefix. The governor remembers past service. -/
structure Counter where
  wall : Nat
  turns : Nat
  stamp : Nat → Nat

def Counter.advance (s : Counter) (bit : Bool) : Counter :=
  let n := s.turns + bit.toNat
  ⟨s.wall+1,n,fun i => if i ≤ s.wall then s.stamp i else n⟩

def governor (g : Stage X R) (release : X → Nat) : Controller (Bool × List X) Counter R where
  initial := ⟨0,0,fun _ => 0⟩
  step s signal := (s.advance signal.1,
    if signal.1 then decisions (g.runs (s.stamp ∘ release) signal.2) s.turns else [])

def hear (release : X → Nat) (scenario : Cadence × List X) (t : Nat) :=
  (scenario.1.live t,Stage.ready release scenario.2 t)

variable (c : Cadence) (g : Stage X R) (release : X → Nat)

private theorem memory (xs : List X) (t : Nat) :
    (governor g release).state (hear release (c,xs)) t =
      ⟨t,c.count t,fun i => c.count (min i t)⟩ := by
  induction t with
  | zero => simp [state,governor,count]
  | succ t ih =>
    rw [state,ih]
    change Counter.advance _ (c.live t) = _
    unfold Counter.advance
    simp only [← c.unit]
    congr 1
    funext i
    split
    · rw [Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)]
    rw [Nat.min_eq_right (by omega)]

theorem choose (p : Plan R) (t : Nat) :
    decisions (p.map c.warp) t = if c.live t then decisions p (c.count t) else [] := by
  unfold decisions
  suffices ∀ n, ((p.map c.warp).zipIdx n).filterMap (fun (s,i) =>
        if s.start = t then some (i,s.route) else none) =
      if c.live t then (p.zipIdx n).filterMap (fun (s,i) =>
        if s.start = c.count t then some (i,s.route) else none) else [] from this _
  intro n
  induction p generalizing n with
  | nil => simp
  | cons s p ih =>
    simp only [List.map_cons,List.zipIdx_cons,List.filterMap_cons,ih,warp,atLive]
    cases c.live t <;> simp

private theorem past (xs : List X) (t : Nat) :
    g.runs ((fun i => c.count (min i t)) ∘ release) (Stage.ready release xs t) =
      g.runs (c.count ∘ release) (Stage.ready release xs t) := by
  suffices ∀ a, book g.width ((fun i => c.count (min i t)) ∘ release) g.cost a (Stage.ready release xs t) =
      book g.width (c.count ∘ release) g.cost a (Stage.ready release xs t) from
    congrArg (List.flatMap g.atSlot) (this 0)
  intro a
  unfold Stage.ready
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : release x ≤ t
    · simp only [List.takeWhile_cons,decide_eq_true_eq,h,if_true,book,beginAt,Function.comp_apply,
        Nat.min_eq_left h]
      rw [ih]
    simp [h,book]

variable [DecidableEq R] {g} {release} {xs : List X}

theorem causal (ok : g.Valid) (sorted : Ordered release xs) :
    (governor g release).follows (hear release) (c,xs)
      ((g.runs (c.count ∘ release) xs).map c.warp) := by
  intro t
  rw [c.choose,issue,c.memory]
  simp only [governor,hear]
  split
  · next h =>
    rw [c.past]
    have ord : Ordered (c.count ∘ release) xs := sorted.imp (fun le => c.monotone le)
    have eq := ok.follows ord (c.count t)
    have clock (i : Nat) :
        (g.controller (c.count ∘ release)).state (Stage.ready (c.count ∘ release) xs) i = i := by
      induction i with
      | zero => rfl
      | succ i ih => rw [state,ih]; rfl
    have same : Stage.ready (c.count ∘ release) xs (c.count t) = Stage.ready release xs t := by
      simp only [Stage.ready,Function.comp_apply,released,of_decide_eq_true h]
    rw [issue,clock,same] at eq
    exact eq
  rfl

end Cadence
end Accelerando.Joint
