import Accelerando.Schedule.Plan

namespace Accelerando.Joint

/-- Each tick lists the selected job indices and routes in index order. -/
abbrev Issue (R : Type) := List (Nat × Route R)

structure Controller (O S R : Type) where
  initial : S
  step : S → O → S × Issue R

namespace Controller
variable {O S R T : Type} (c : Controller O S R)

def state (input : Nat → O) : Nat → S
  | 0 => c.initial
  | k+1 => (c.step (state input k) (input k)).1

def issue (input : Nat → O) (tick : Nat) : Issue R :=
  (c.step (c.state input tick) (input tick)).2

theorem past {x y : Nat → O} {t : Nat} (h : ∀ k, k < t → x k = y k) :
    c.state x t = c.state y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [state, state, ih fun k hk => h k (by omega), h t (by omega)]

theorem causal {x y : Nat → O} {t : Nat} (h : ∀ k, k ≤ t → x k = y k) :
    c.issue x t = c.issue y t := by
  unfold issue
  rw [c.past fun k hk => h k (Nat.le_of_lt hk), h _ (Nat.le_refl _)]

def decisions (plan : Plan R) (tick : Nat) : Issue R :=
  plan.zipIdx.filterMap fun (s,i) => if s.start = tick then some (i,s.route) else none

/-- The target, not the policy, owes a justification of what it exposes. -/
def follows (expose : T → Nat → O) (t : T) (plan : Plan R) :=
  ∀ k, decisions plan k = c.issue (expose t) k

def clock [DecidableEq R] (m : Model T R) (expose : T → Nat → O) :=
  m.clock (c.follows expose)

theorem refinement [DecidableEq R] (m : Model T R) (expose : T → Nat → O) :
    (c.clock m expose).Refines m.clock := m.restrict _

end Controller
end Accelerando.Joint
