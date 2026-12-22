import Accelerando.Schedule.Clutch

namespace Accelerando.Joint

/-- Continue on the ordinary script until an identified checkpoint
    fails. Handoff opens a successor while this context drains. -/
structure Cutover (A : Type) where
  ordinary : Nat
  edge : Nat → Nat
  handoff : Nat → Nat
  history : Nat → Nat → A
  room : ∀ k, k < ordinary → edge k ≤ handoff k ∧ edge k ≤ handoff ordinary
  before : ∀ k, k < ordinary → ∀ t, t < edge k → history k t = history ordinary t

namespace Cutover
open Clutch
variable {A : Type} (c : Nat → Cutover A)

abbrev Verdicts := Nat → Nat → Option Nat

def origin (cut : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => origin cut i + (c i).handoff (cut i)

def view (cut : Nat → Nat) (u i : Nat) :=
  let start := origin c cut i
  if start ≤ u then some ((c i).history (cut i) (u-start)) else none

/-- The lone failure pulse for a context, stamped on the service clock. -/
def pulse (cut : Nat → Nat) (clock : Cadence) : Verdicts := fun i t =>
  if cut i < (c i).ordinary ∧ clock.atTick (origin c cut i + (c i).edge (cut i)) = t
  then some (cut i) else none

def latch (xs : Nat → Option Nat) : Nat → Option Nat
  | 0 => xs 0
  | t+1 => match xs (t+1) with
    | some k => some k
    | none => latch xs t

def guess (v : Verdicts) (t i : Nat) := (latch (v i) t).getD (c i).ordinary

def drive (signal : Nat → Bool) (v : Verdicts) (t i : Nat) :=
  if signal t then view c (guess c v t) (advance signal t) i else none

theorem causal {s s' : Nat → Bool} {x y : Verdicts} {t : Nat}
    (grant : ∀ j, j ≤ t → s j = s' j) (same : ∀ i j, j ≤ t → x i j = y i j) :
    drive c s x t = drive c s' y t := by
  have eq : ∀ j, j ≤ t → advance s j = advance s' j ∧ ∀ i, latch (x i) j = latch (y i) j := by
    intro j
    induction j with
    | zero => exact fun h => ⟨rfl,fun i => same i 0 h⟩
    | succ j ih =>
      intro h
      obtain ⟨clock,events⟩ := ih (by omega)
      exact ⟨by rw [advance,advance,clock,grant _ (by omega)],
        fun i => by rw [latch,latch,same _ _ h,events]⟩
  obtain ⟨clock,events⟩ := eq t (Nat.le_refl _)
  have g : guess c x t = guess c y t := by funext i; rw [guess,guess,events]
  funext i
  rw [drive,drive,clock,grant _ (Nat.le_refl _),g]

private theorem caught (k date t : Nat) (ok : Prop) [Decidable ok] :
    latch (fun i => if ok ∧ date = i then some k else none) t =
      if ok ∧ date ≤ t then some k else none := by
  induction t with
  | zero => simp [latch]
  | succ t ih =>
    rw [latch,ih]
    by_cases h : date = t+1
    · by_cases a : ok <;> simp [h,a]
    simp [h,show date ≤ t+1 ↔ date ≤ t by omega]

variable (cut : Nat → Nat) (clock : Cadence)

theorem follows (bound : ∀ i, cut i ≤ (c i).ordinary) (t i : Nat) :
    drive c clock.live (pulse c cut clock) t i =
      if clock.live t then view c cut (clock.count t) i else none := by
  rw [drive,ticks]
  split
  case isFalse => rfl
  next live =>
    let g := guess c (pulse c cut clock) t
    let u := clock.count t
    have now : clock.atTick u = t := clock.atLive.mpr ⟨live,rfl⟩
    have known (j : Nat) :
        g j = cut j ∨ (cut j < (c j).ordinary ∧ g j = (c j).ordinary ∧
          u < origin c cut j + (c j).edge (cut j)) := by
      unfold g guess pulse
      rw [caught,← now]
      simp only [clock.order]
      split
      · exact Or.inl rfl
      next h =>
        have := bound j
        by_cases e : cut j = (c j).ordinary
        · exact Or.inl e.symm
        exact Or.inr ⟨by omega,rfl,by omega⟩
    have starts : ∀ j, origin c g j = origin c cut j ∨
        (u < origin c g j ∧ u < origin c cut j) := by
      intro j
      induction j with
      | zero => exact Or.inl rfl
      | succ j ih =>
        rw [origin,origin]
        rcases ih with e|later
        · rw [e]
          rcases known j with h|⟨lt,h,late⟩
          · exact Or.inl (by rw [h])
          have := (c j).room _ lt
          rw [h]
          exact Or.inr (by omega)
        exact Or.inr (by omega)
    change view c g u i = view c cut u i
    unfold view; dsimp only
    rcases starts i with eq|⟨a,b⟩
    · rw [eq]
      split
      · rcases known i with h|⟨lt,h,later⟩
        · rw [h]
        rw [h,(c i).before _ lt _ (by omega)]
      rfl
    rw [if_neg (by omega),if_neg (by omega)]

end Cutover
end Accelerando.Joint
