import Accelerando.Bounds.Lottery
import Accelerando.Schedule.Policy

namespace Accelerando.Joint
open Embargo

/-- At release the public history is fixed. An admission channel may
    leak an input-dependent symbol. Reads may be adaptive, but each
    value takes time to cross the channel. -/
structure Feed (X K V : Type) (a : Nat) where
  advice : X → Fin a
  value : X → K → V
  ask : X → K → Nat

namespace Feed
variable {X K V S : Type} {a delay cut q n m : Nat}

abbrev Reply (K V : Type) := K → Option V

def answers (f : Feed X K V a) (latency : Nat) (x : X) (t : Nat) : Reply K V :=
  fun k => if f.ask x k + latency ≤ t then some (f.value x k) else none

/-- The transition may itself make predictions; no size bound on state. -/
def run (f : Feed X K V a) (seed : Fin a → S) (step : S → Reply K V → S)
    (latency : Nat) (x : X) : Nat → S
  | 0 => seed (f.advice x)
  | k+1 => step (f.run seed step latency x k) (f.answers latency x k)

def blind (seed : Fin a → S) (step : S → Reply K V → S) (hint : Fin a) : Nat → S
  | 0 => seed hint
  | k+1 => step (blind seed step hint k) (fun _ => none)

variable (f : Feed X K V a) (seed : Fin a → S) (step : S → Reply K V → S)

theorem embargo (x : X) (before : cut ≤ delay) :
    f.run seed step delay x cut = blind seed step (f.advice x) cut := by
  induction cut with
  | zero => rfl
  | succ t ih =>
    have clear : f.answers delay x t = fun _ => none := by
      funext k
      exact if_neg (by omega)
    rw [run,blind,ih (by omega),clear]

/-- Project an arbitrary speculative history to guesses about assembled
    values. The machine can use any deterministic scheduling policy. -/
theorem predicts (before : cut ≤ delay) (assemble : S → Ticket q n)
    (room : ∀ s, (assemble s).length = m)
    (once : ∀ s, ((assemble s).map Prod.fst).Nodup) :
    ∃ w : Wheel q n a m, ∀ x,
      assemble (f.run seed step delay x cut) = w.showAt (f.advice x) := by
  refine ⟨⟨fun i => assemble (blind seed step i cut),fun _ => room _,fun _ => once _⟩,fun x => ?_⟩
  rw [embargo _ _ _ _ before]

end Feed
end Accelerando.Joint
