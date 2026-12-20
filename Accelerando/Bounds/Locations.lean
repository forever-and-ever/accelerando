import Accelerando.Bounds.Service
import Accelerando.Schedule.Calendar

namespace Accelerando.Palette
open Joint

structure Sites (K J L : Type) where
  source : K → L
  dest : J → L

namespace Sites
variable {K J L C V R S T : Type} {path : Path C} {a : Alphabet C V}
    {l : Ledger K J V} {x : K → V} {m : Fabric C R} {plan : Plan R} {d : Nat}
    {c : Contract S} {answer : (K → V) → J → V} {e : Experiment c answer}
    {p : Behavior S T} {sites : Sites K J L} {pays required : List L}

/-- Neither a price nor sensitivity enters the projection. The same
    sector can transfer many logical cells. -/
structure Charged (sites : Sites K J L) (a : Alphabet C V) (path : Path C)
    (l : Ledger K J V) (x : K → V) (pays : List L) : Prop where
  read : ∀ k ∈ inventory path (reads a l), sites.source k ∈ pays
  write : ∀ j ∈ inventory path (writes a l x), sites.dest j ∈ pays

def Mandatory (sites : Sites K J L) (e : Experiment c answer)
    (x : K → V) (required : List L) :=
  ∀ z ∈ required, (∃ k, sites.source k = z ∧ EssentialAt (fun y i => y i) answer x k) ∨
    (∃ j, sites.dest j = z ∧ e.extract (e.start x) j ≠ answer x j)

theorem covered [DecidableEq R] (forced : sites.Mandatory e x required)
    (paid : sites.Charged a path l x pays)
    (run : m.Run path plan d) (law : Local a path x l)
    (init : l.initial = e.extract (e.start x)) (ok : Implements p c)
    (replay : ∀ y, SameChoices a path l x y →
      ∃ u r, p.returns (e.start y) u r ∧ e.extract u = result a path l y) :
    required ⊆ pays := by
  obtain ⟨det,target⟩ := run.necessary law init ok replay
  intro z mem
  rcases forced _ mem with ⟨k,rfl,vital⟩ | ⟨j,rfl,changed⟩
  · exact paid.read _ (det.mustObserve vital)
  exact paid.write _ (target j changed)

end Sites
end Accelerando.Palette
