import Accelerando.Schedule.Cutover

namespace Accelerando.Joint.Cutover
open Clutch

variable {A : Type} (c : Nat → Cutover A)

/-- The branch sensor consults only *previous* verdicts, in contrast
    with issue which sees the result of the current poll. -/
def prior (v : Verdicts) : Nat → Nat → Nat
  | 0, i => (c i).ordinary
  | t+1, i => guess c v t i

def Emits (signal : Nat → Bool) (fail : Nat → Nat → Prop) (v : Verdicts) :=
  ∀ i t j, v i t = some j ↔
    signal t ∧ prior c v t i = (c i).ordinary ∧ j < (c i).ordinary ∧
    origin c (prior c v t) i + (c i).edge j = advance signal t ∧ fail i j

variable {signal : Nat → Bool} {fail : Nat → Nat → Prop}

private theorem seen {v w : Verdicts} {t : Nat}
    (h : ∀ u, u < t → ∀ i, v i u = w i u) : prior c v t = prior c w t := by
  cases t with
  | zero => rfl
  | succ t =>
    funext i
    have l : latch (v i) t = latch (w i) t := by
      induction t with
      | zero => exact h 0 (by decide) i
      | succ t ih =>
        rw [latch,latch,h _ (by omega),ih (fun u hu => h u (by omega))]
    simp [prior,guess,l]

theorem unique {v w : Verdicts} (x : Emits c signal fail v) (y : Emits c signal fail w) :
    v = w := by
  suffices ∀ t i, v i t = w i t from funext fun i => funext fun t => this t i
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro i
    have same (j : Nat) : v i t = some j ↔ w i t = some j := by rw [x,y,seen c ih]
    cases a : v i t with
    | some j => exact ((same j).mp a).symm
    | none =>
      cases b : w i t with
      | none => rfl
      | some j => exact absurd ((same j).mpr b) (by simp [a])

structure Tests (cut : Nat → Nat) (fail : Nat → Nat → Prop) : Prop where
  bound : ∀ i, cut i ≤ (c i).ordinary
  positive : ∀ i j, j < (c i).ordinary → 0 < (c i).edge j
  order : ∀ i j k, j < k → k < (c i).ordinary → (c i).edge j < (c i).edge k
  verdict : ∀ i j, j < (c i).ordinary → j ≤ cut i → (fail i j ↔ j = cut i)

variable (cut : Nat → Nat) (clock : Cadence)

private theorem predicted (t i : Nat) :
    prior c (pulse c cut clock) t i =
      if cut i < (c i).ordinary ∧ origin c cut i + (c i).edge (cut i) < clock.count t
      then cut i else (c i).ordinary := by
  simp only [clock.before]
  cases t with
  | zero => simp [prior]
  | succ t =>
    simp only [prior,guess]
    unfold pulse
    rw [caught]
    simp only [Nat.lt_succ_iff]
    split <;> rfl

theorem generate (tests : Tests c cut fail) :
    Emits c clock.live fail (pulse c cut clock) := by
  intro i t j
  let g := prior c (pulse c cut clock) t
  let u := clock.count t
  have starts (a : Nat) : origin c g a = origin c cut a ∨
      u ≤ origin c g a ∧ u ≤ origin c cut a := by
    induction a with
    | zero => exact Or.inl rfl
    | succ a ih =>
      rw [origin,origin]
      rcases ih with e|later
      · rw [e,show g a = _ from predicted c cut clock t a]
        have := tests.bound a
        by_cases eq : cut a = (c a).ordinary
        · rw [eq,if_neg (by omega)]; exact Or.inl rfl
        have := (c a).room (cut a) (by omega)
        split
        · exact Or.inl rfl
        next h => exact Or.inr (by unfold u; omega)
      exact Or.inr (by omega)
  have atEdge (lt : j < (c i).ordinary) :
      origin c g i + (c i).edge j = u ↔ origin c cut i + (c i).edge j = u := by
    have := tests.positive i j lt
    rcases starts i with e|later
    · rw [e]
    omega
  rw [ticks]
  constructor
  · intro got
    unfold pulse at got
    split at got
    · next h =>
        obtain rfl := Option.some.inj got
        obtain ⟨live,now⟩ := clock.atLive.mp h.2
        exact ⟨live,by rw [predicted,if_neg (by omega)],h.1,(atEdge h.1).mpr now,
          (tests.verdict i _ h.1 (Nat.le_refl _)).mpr rfl⟩
    contradiction
  rintro ⟨live,first,lt,atTime,bad⟩
  have date := (atEdge lt).mp atTime
  have le : j ≤ cut i := by
    apply Nat.le_of_not_gt
    intro h
    have earlier := tests.order i (cut i) j (by omega) lt
    rw [predicted,if_pos ⟨by omega,by unfold u at date; omega⟩] at first
    omega
  have eq := (tests.verdict i j lt le).mp bad
  subst j
  rw [pulse,if_pos ⟨lt,clock.atLive.mpr ⟨live,date⟩⟩]

end Accelerando.Joint.Cutover
