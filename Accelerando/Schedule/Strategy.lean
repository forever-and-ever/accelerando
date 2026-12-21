import Accelerando.Schedule.Policy

namespace Accelerando.Joint
open Controller

/-- The obligations of a *common* controller, before committing
    to a state space, a circuit or a particular search algorithm. -/
structure Scenario (T O R : Type) where
  expose : T → Nat → O
  plan : T → Plan R

namespace Scenario
variable {T O R : Type} (a : Scenario T O R)

def Consistent :=
  ∀ x y t, (∀ k, k ≤ t → a.expose x k = a.expose y k) →
    decisions (a.plan x) t = decisions (a.plan y) t

def Realized {S : Type} (c : Controller O S R) :=
  ∀ x, c.follows a.expose x (a.plan x)

theorem necessary {S : Type} {c : Controller O S R} (h : a.Realized c) :
    a.Consistent := by
  intro x y t same
  rw [h x t,h y t,c.causal same]

abbrev History (O : Type) := List O

def history (s : Nat → O) (n : Nat) := (List.range n).map s

theorem length (s : Nat → O) (n : Nat) : (history s n).length = n := by simp [history]

theorem extend (s : Nat → O) (n : Nat) :
    history s (n+1) = history s n ++ [s n] := by simp [history,List.range_succ]

def remember (choose : History O → Issue R) : Controller O (History O) R where
  initial := []
  step h o := let next := h ++ [o]; (next,choose next)

theorem saved (choose : History O → Issue R) (s : Nat → O) (n : Nat) :
    (remember choose).state s n = history s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [state,ih,extend]
    rfl

def compatible (h : History O) (x : T) := history (a.expose x) h.length = h

theorem present (x : T) (n : Nat) : a.compatible (history (a.expose x) n) x := by
  rw [compatible,length]

def lookup (select : History O → Option T) :=
  remember fun h => match select h with
    | none => []
    | some x => decisions (a.plan x) (h.length - 1)

theorem sufficient (h : a.Consistent) (select : History O → Option T)
    (find : ∀ w, (∃ x, a.compatible w x) → ∃ y, select w = some y ∧ a.compatible w y) :
    a.Realized (a.lookup select) := by
  intro x t
  let w := history (a.expose x) (t+1)
  obtain ⟨y,found,eq⟩ := find w ⟨x,a.present _ _⟩
  unfold Controller.issue lookup
  rw [saved]
  change decisions (a.plan x) t =
    (match select (history (a.expose x) t ++ [a.expose x t]) with
    | none => []
    | some y => decisions (a.plan y) ((history (a.expose x) t ++ [a.expose x t]).length - 1))
  rw [← extend,found,length]
  apply h
  intro k le
  unfold compatible w at eq
  rw [length] at eq
  have atK := congrArg (fun l => l[k]?) eq
  have lt : k < (List.range (t+1)).length := by simp; omega
  simpa [history,List.getElem?_eq_getElem lt] using atK.symm

/-- No choice principle is needed for a searchable experimental cohort. -/
theorem finite [DecidableEq O] (h : a.Consistent)
    (cases : List T) (all : ∀ x, x ∈ cases) :
    a.Realized (a.lookup fun w =>
      cases.find? fun x => history (a.expose x) w.length == w) := by
  apply a.sufficient h
  rintro w ⟨x,hx⟩
  generalize eq : List.find? _ cases = got
  cases got with
  | none =>
    have no := List.find?_eq_none.mp eq x (all x)
    simp [show history (a.expose x) w.length = w from hx] at no
  | some y =>
    have yes := List.find?_some eq
    exact ⟨y,rfl,eq_of_beq yes⟩

theorem implementable : a.Consistent ↔
    ∃ c : Controller O (History O) R, a.Realized c := by
  classical
  constructor
  · intro h
    let pick := fun w => if e : ∃ y, a.compatible w y then some e.choose else none
    refine ⟨_,a.sufficient h pick ?_⟩
    intro w yes
    exact ⟨_,dif_pos yes,yes.choose_spec⟩
  rintro ⟨_,good⟩
  exact a.necessary good

end Scenario
end Accelerando.Joint
