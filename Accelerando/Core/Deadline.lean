import Accelerando.Core.Worst

namespace Accelerando

/-- The boundary is a deadline, not a particular optimizer or a fuel limit. -/
structure Clock (T : Type) where
  meets : T → Nat → Prop
  later : ∀ {t a b}, meets t a → a ≤ b → meets t b

namespace Clock
variable {S T : Type} {c : Contract S} {p : Behavior S T}
    {eligible : Behavior S T → Prop} {lo hi : Nat} {old next : Clock T}

def Total (m : Clock T) (c : Contract S) (p : Behavior S T) :=
  ∀ t, p.Run c t → ∃ d, m.meets t d

def Within (m : Clock T) (c : Contract S) (p : Behavior S T) (d : Nat) :=
  ∀ t, p.Run c t → m.meets t d

theorem Within.total {m : Clock T} {d : Nat} (ok : m.Within c p d) : m.Total c p :=
  fun t h => ⟨d, ok t h⟩

def Refines (next old : Clock T) := ∀ t d, next.meets t d → old.meets t d

theorem Refines.trans {last : Clock T} (first : next.Refines old)
    (second : last.Refines next) : last.Refines old :=
  fun t d h => first t d (second t d h)

theorem Refines.total (refine : next.Refines old) (h : next.Total c p) : old.Total c p := by
  intro t ran
  obtain ⟨d,ok⟩ := h t ran
  exact ⟨d,refine _ _ ok⟩

/-- The lower bound has to survive the rival's choice of schedule on
    the same run. No malformed or unpriceable implementation is needed. -/
def Exclusion (m : Clock T) (c : Contract S) (eligible : Behavior S T → Prop) (lo : Nat) :=
  ∀ q, eligible q → Implements q c → m.Total c q →
    ∃ t, q.Run c t ∧ ∀ d, m.meets t d → lo ≤ d

structure Sandwich (m : Clock T) (c : Contract S) (eligible : Behavior S T → Prop)
    (p : Behavior S T) (lo hi : Nat) : Prop where
  correct : Implements p c
  admitted : eligible p
  attain : m.Within c p hi
  exclude : m.Exclusion c eligible lo

abbrev Optimal (m : Clock T) (c : Contract S) (eligible : Behavior S T → Prop)
    (p : Behavior S T) (d : Nat) := m.Sandwich c eligible p d d

theorem Exclusion.transport (bound : old.Exclusion c eligible lo)
    (refine : next.Refines old) : next.Exclusion c eligible lo := by
  intro q ok correct total
  obtain ⟨t,ran,hit⟩ := bound q ok correct (refine.total total)
  exact ⟨t,ran,fun d paid => hit d (refine t d paid)⟩

theorem Sandwich.strengthen (h : old.Sandwich c eligible p lo hi)
    (refine : next.Refines old) (fits : next.Within c p hi) :
    next.Sandwich c eligible p lo hi :=
  ⟨h.correct, h.admitted, fits, h.exclude.transport refine⟩

theorem Sandwich.excludes (h : old.Sandwich c eligible p lo hi)
    {q : Behavior S T} {d : Nat} (ok : eligible q) (correct : Implements q c)
    (fits : old.Within c q d) : lo ≤ d := by
  obtain ⟨t,ran,hit⟩ := h.exclude q ok correct fits.total
  exact hit d (fits t ran)

theorem Sandwich.tight (h : old.Sandwich c eligible p lo hi) :
    ∃ t, p.Run c t ∧ old.meets t hi ∧ ∀ d, old.meets t d → lo ≤ d := by
  obtain ⟨t,ran,hit⟩ := h.exclude p h.admitted h.correct h.attain.total
  exact ⟨t,ran,h.attain t ran,hit⟩

/-- Give the challenger the relaxation. The defender must meet its
    bound under the actual mechanism. Neither its policy nor its
    presentation restrictions affect the challenger's search space. -/
structure Duel (challenger defender : Clock T) (c : Contract S)
    (eligible : Behavior S T → Prop) (p : Behavior S T) (d : Nat) : Prop where
  correct : Implements p c
  admitted : eligible p
  refines : defender.Refines challenger
  attain : defender.Within c p d
  exclude : challenger.Exclusion c eligible d

namespace Duel
variable {fast slow : Clock T} {d : Nat}

theorem enter (proof : fast.Optimal c eligible p d) (refine : slow.Refines fast)
    (pay : slow.Within c p d) : Duel fast slow c eligible p d :=
  ⟨proof.correct,proof.admitted,refine,pay,proof.exclude⟩

/-- Includes any intervening policy: one only needs the two deadline
    inclusions, not equality of traces, placements or choices. -/
theorem between {middle : Clock T} (win : Duel fast slow c eligible p d)
    (first : slow.Refines middle) (last : middle.Refines fast) :
    middle.Optimal c eligible p d :=
  ⟨win.correct,win.admitted,fun t ran => first _ _ (win.attain t ran),win.exclude.transport last⟩

theorem rules (win : Duel fast slow c eligible p d) :
    slow.Optimal c eligible p d :=
  win.between (fun _ _ h => h) win.refines

end Duel

/-- Reuse an exact scalar price only after proving its deadline semantics. -/
theorem Sandwich.scalar (h : old.Sandwich c eligible p lo hi) {price : T → Nat}
    (exactly : ∀ t d, old.meets t d ↔ price t ≤ d) :
    WorstCertified c eligible price p lo hi := by
  refine ⟨h.correct, h.admitted, fun t ran => (exactly t hi).mp (h.attain t ran), ?_⟩
  intro q ok correct
  have total : old.Total c q := fun t _ => ⟨_,(exactly t _).mpr (Nat.le_refl _)⟩
  obtain ⟨t,ran,hit⟩ := h.exclude q ok correct total
  exact ⟨t,ran,hit _ ((exactly t _).mpr (Nat.le_refl _))⟩

end Clock
end Accelerando
