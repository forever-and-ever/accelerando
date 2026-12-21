import Accelerando.Results.Utf8.Dispatch
import Accelerando.Schedule.Debit

namespace Accelerando.Utf8.Hot
open Joint Joint.Scoreboard Joint.Overhang Zen2 Zen2.Weir

def loads (w : Nat → Nat) (i : Nat) := 16*(w i+1)+1
def work (w : Nat → Nat) (n : Nat) := demand (loads w) (List.range n)
def phase (i : Nat) := decide (i%2 = 1)
def opening (w : Nat → Nat) (i : Nat) := work w i/2
def film (w : Nat → Nat) (i : Nat) := script (phase i) true (opening w i) (w i)
def offer (w : Nat → Nat) (i : Nat) := jobs (core (phrase true (w i)))

theorem roll (w : Nat → Nat) (i : Nat) :
    work w (i+1) = work w i + loads w i := by
  rw [work,List.range_succ,demand_append]
  rfl

theorem parity (w : Nat → Nat) (i : Nat) : work w i%2 = i%2 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [roll,loads]; omega

theorem line (w : Nat → Nat) (n : Nat) :
    Belt .front cap (tabulate debt) 19 0 (opening w n) false (phase n)
      ((List.range n).flatMap (film w)) := by
  induction n with
  | zero =>
    simp [opening,work,demand,phase]
    exact Belt.empty
  | succ n ih =>
    have a := release (phase n) true (opening w n) (w n)
    have next : phase (n+1) = !phase n := by
      unfold phase; by_cases e : n%2 = 1
      · rw [decide_eq_true e,decide_eq_false (by omega)]; rfl
      rw [decide_eq_false e,decide_eq_true (by omega)]; rfl
    have starts : opening w (n+1) = opening w n + span (phase n) (w n) := by
      unfold opening span phase
      rw [roll,loads]
      have := parity w n
      by_cases h : n%2 = 1 <;> simp [h] <;> omega
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,next,starts]
    exact ih.append a.2.2

/-- A single timeline pays for every prefix, not just pairs of
    equal, periodic invocations. w[i] counts non-final blocks. -/
theorem schedule (w : Nat → Nat) (n : Nat) :
    Batch supply (offer w) (fun i => plan (film w i)) (List.range n) (opening w n+19) ∧
      Retires straight .front 19 (opening w n+19) 5 ((List.range n).flatMap (film w)) :=
  (line w n).batch bank (fun _ _ => seated ..) (Nat.le_refl _)

end Accelerando.Utf8.Hot
