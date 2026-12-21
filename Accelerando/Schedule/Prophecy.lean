import Accelerando.Schedule.Strategy
import Accelerando.Schedule.Exclude

namespace Accelerando.Joint.Prophecy
open Controller

def occupy (b : Bool) : Route Bool := ⟨2,[⟨b,0,1⟩,⟨b,1,1⟩]⟩
def late (b : Bool) : Route Bool := ⟨1,[⟨b,0,1⟩]⟩

def model : Model Bool Bool where
  supply _ _ := 1
  lower b := [{routes := [occupy false,occupy true]}, {routes := [late b],release := 1}]

def observe (b : Bool) (t : Nat) := if t = 0 then none else some b

theorem offline (b : Bool) : model.clock.meets b 2 := by
  refine ⟨[⟨0,occupy (!b)⟩,⟨1,late b⟩],?_⟩
  cases b <;> decide +kernel

private theorem forced {plan : Plan Bool} {b : Bool}
    (legal : Legal model.supply .single (model.lower b) plan) (done : Done plan 2) :
    decisions plan 0 = [(0,occupy (!b))] := by
  have len : plan.length = 2 := legal.length
  obtain _ | ⟨x,_ | ⟨y,_ | _⟩⟩ := plan <;> simp at len
  have choices : ∀ k : Bool,
      ∀ s ∈ boxes (model.lower k) 2 0, ∀ t ∈ boxes (model.lower k) 2 1,
        Legal model.supply .single (model.lower k) [s,t] →
          decisions [s,t] 0 = [(0,occupy (!k))] := by decide +kernel
  exact choices b x (legal.covered done _ _ rfl) y (legal.covered done _ _ rfl) legal

/-- No amount of private memory makes the first decision depend on
    the next observation. Even a stationary, two-port machine separates
    the quantifiers ∀ traces ∃ plan and ∃ controller ∀ traces. -/
theorem blind {S : Type} (c : Controller (Option Bool) S Bool) :
    ¬∀ b, (c.clock model observe).meets b 2 := by
  intro h
  have issued (b : Bool) : c.issue (observe b) 0 = [(0,occupy (!b))] := by
    obtain ⟨_,legal,follows,done⟩ := h b
    exact (follows 0).symm.trans (forced legal done)
  have same := c.causal (x := observe true) (y := observe false) (t := 0)
    (fun k le => by rw [Nat.eq_zero_of_le_zero le]; rfl)
  rw [issued,issued] at same
  contradiction

def wait : Scenario Bool (Option Bool) Bool :=
  ⟨observe,fun b => [⟨0,occupy false⟩,⟨2,late b⟩]⟩

theorem online : ∃ c : Controller (Option Bool) (List (Option Bool)) Bool,
    ∀ b, (c.clock model observe).meets b 3 := by
  have consistent : wait.Consistent := by
    intro x y t same
    cases t with
    | zero => rfl
    | succ n =>
      have eq : some x = some y := same 1 (by omega)
      rw [Option.some.inj eq]
  have ok := wait.finite consistent [false,true] (by intro b; cases b <;> simp)
  refine ⟨_,fun b => ⟨wait.plan b,?_,ok b,?_⟩⟩
  all_goals cases b <;> decide +kernel

end Accelerando.Joint.Prophecy
