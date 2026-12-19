import Accelerando.Bounds.Adaptive
import Accelerando.Bounds.Write

namespace Accelerando.Patch

variable {State Key Place Value Event : Type} {width : Nat}
    {address : Place → Key} {answer : (Key → Value) → Place → Value}
    {read write : Event → Nat} {x : Key → Value} {seen : List Key}
    {change : Place → Option Value} {trace : List Event}

def render (address : Place → Key) (change : Place → Option Value)
    (x : Key → Value) : Place → Value := fun i => (change i).getD (x (address i))

/-- On any entry agreeing at all observed keys, the very same writes
    must be correct, even if the untouched memory differs. -/
def Stable (address : Place → Key) (answer : (Key → Value) → Place → Value)
    (x : Key → Value) (seen : List Key) (change : Place → Option Value) :=
  ∀ y, (∀ k ∈ seen, x k = y k) → render address change y = answer y

def Covers (address : Place → Key) (change : Place → Option Value)
    (width : Nat) (write : Event → Nat) (trace : List Event) :=
  ∃ touched : List Key, (∀ i, change i ≠ none → address i ∈ touched) ∧
    touched.length ≤ width * demand write trace

def Solves (address : Place → Key) (answer : (Key → Value) → Place → Value)
    (read : Event → Nat)
    (step : State → Adaptive.Action State Key Value (Place → Option Value) Event width)
    (s : State) :=
  ∀ x, ∃ ids ops patch, Adaptive.Exec (fun m : Key → Value => m) read step x s ids ops patch ∧
    render address patch x = answer x

theorem replay
    {step : State → Adaptive.Action State Key Value (Place → Option Value) Event width}
    {s : State} (correct : Solves address answer read step s)
    (run : Adaptive.Exec (fun m : Key → Value => m) read step x s seen trace change) :
    Stable address answer x seen change := by
  intro y same
  obtain ⟨_, _, patch, other, result⟩ := correct y
  rw [Adaptive.replay run other same, result]

theorem Stable.mustRead (ok : Stable address answer x seen change) {k : Key}
    (disjoint : ∀ i, address i ≠ k)
    (matters : EssentialAt (fun m : Key → Value => m) answer x k) : k ∈ seen := by
  obtain ⟨y, same, diff⟩ := matters
  apply Classical.byContradiction
  intro skip
  apply diff
  rw [← ok x (by simp), ← ok y (fun i hi => same i (by rintro rfl; contradiction))]
  funext i
  exact congrArg (change i).getD (same _ (disjoint i))

theorem Stable.readOrWrite (ok : Stable address answer x seen change) (i : Place)
    (vary : ∃ y, (∀ k, k ≠ address i → x k = y k) ∧
      x (address i) ≠ y (address i) ∧ answer x i = answer y i) :
    address i ∈ seen ∨ change i ≠ none := by
  obtain ⟨y, same, diff, fixed⟩ := vary
  by_cases skip : address i ∈ seen
  · exact Or.inl skip
  refine Or.inr fun untouched => diff ?_
  rw [← ok x (by simp), ← ok y (fun k hk => same k (by rintro rfl; contradiction))] at fixed
  simpa [render, untouched] using fixed

theorem Stable.mustWrite (ok : Stable address answer x seen change)
    {i : Place} (diff : x (address i) ≠ answer x i) : change i ≠ none := by
  intro keep
  apply diff
  rw [← ok x (by simp)]
  simp [render, keep]

end Accelerando.Patch
