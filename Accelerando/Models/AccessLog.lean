import Accelerando.Models.Footprint

namespace Accelerando.AArch64

/-- Collect the actual address stream, starting with the caller's registers
    and advancing the data state as well as the pointer registers. -/
def accessLog (x : Memory) : State → List Insn → List Sector × List Nat
  | _, [] => ([], [])
  | s, i::is =>
    let rest := accessLog x (advance x s i) is
    (inputs s i ++ rest.1, sectors s i ++ rest.2)

private theorem sameKeys {z s : State} {i : Insn}
    (ok : legal z i) (same : ∀ b ≤ 4, s.offset b = z.offset b) :
    inputs s i = inputs z i ∧ sectors s i = sectors z i := by
  cases i <;> simp [legal, inputs, sectors] at ok ⊢
  all_goals
    first | rw [same _ ok.2.1] | rw [same _ (by omega)]

theorem accessLog_eq {path : List Insn} {stores : List Nat} {z s : State}
    (x : Memory) (ok : scan z path = some stores)
    (same : ∀ b ≤ 4, s.offset b = z.offset b) :
    accessLog x s path = (readKeys z path, stores) := by
  induction path generalizing stores z s with
  | nil =>
    simp only [scan, Option.some.injEq] at ok
    rw [← ok]; rfl
  | cons i is ih =>
    have valid : legal z i := by
      apply Classical.byContradiction
      intro bad
      simp [scan, bad] at ok
    cases h : scan (advance (fun _ => 0) z i) is with
    | none => simp only [scan, if_pos valid, h, Option.map_none, reduceCtorEq] at ok
    | some keys =>
      simp only [scan, if_pos valid, h, Option.map_some, Option.some.injEq] at ok
      have next : ∀ b ≤ 4,
          (advance x s i).offset b = (advance (fun _ => 0) z i).offset b := by
        intro b hb
        cases i <;> simp [advance, replace, same b hb]
      obtain ⟨loads, writes⟩ := sameKeys valid same
      simp only [accessLog, ih h next, loads, writes, readKeys, ok]

end Accelerando.AArch64
