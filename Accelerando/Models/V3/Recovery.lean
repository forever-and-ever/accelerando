import Accelerando.Models.V3.Credit

namespace Accelerando.V3.Scalar
open Puncture Cone Joint

abbrev Input (n : Nat) := Board n 8 (BitVec 8)

variable {n : Nat} {Y S : Type} {result : Input n → Y} {c : Contract S}
    {e : Experiment c result} {q : Behavior S Trace}

/-- Choose one legal returned execution on each input of the experiment.
    Other executions need not have the same path or a cheap schedule. -/
structure Ledger (e : Experiment c result) (q : Behavior S Trace) where
  final : Input n → S
  tr : Input n → Trace
  seen : Input n → Rows n
  occurs : ∀ x, q.returns (e.start x) (final x) (tr x)
  width : ∀ x, Width (tr x).path (seen x)
  changes : ∀ x y, e.extract (final x) ≠ e.extract (final y) →
    Account.Distinguishes x y (account (tr x) (seen x)) (account (tr y) (seen y))

def accounts (e : Experiment c result) (q : Behavior S Trace) := Nonempty (Ledger e q)

theorem impossible {cut : Nat} (hi : cut ≤ 6) (size : n = 4*(cut-2)) :
    ¬ (256:Nat)^8 ≤ (cut+3)*(Cone.alphabet 8 3 * Cone.alphabet 8 1)*n^8 := by
  have a := Nat.mul_le_mul_right (Cone.alphabet 8 3 * Cone.alphabet 8 1)
    (show cut+3 ≤ 9 by omega)
  have b := Nat.pow_le_pow_left (show n ≤ 16 by omega) 8
  exact Nat.not_le_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul a b) (by decide +kernel))

/-- The deadline is denied to some whole execution, not just one
    ordering or schedule of a chosen implementation. -/
theorem excludes (recover : Recovers result) (e : Experiment c result)
    {m : Nat} (lo : 2 ≤ m) (hi : m ≤ 4) (size : n = 4*m) :
    model.Exclusion c (accounts e) (m+6) := by
  rintro q ⟨l⟩ right _
  have path (x) : q.Run c (l.tr x) := ⟨_,_,e.legal x,l.occurs x⟩
  by_cases early : ∀ x, model.meets (l.tr x) (m+5)
  · exfalso
    let table := fun x => account (l.tr x) (l.seen x)
    have restricted (x) : ∃ due, (table x).Fits (m+2) due := by
      obtain ⟨p,legal,paid,done⟩ := early x
      exact ⟨_,thin (l.width x) legal paid done (by omega) (by omega) (by omega)⟩
    have law (x y) (ne : result x ≠ result y) : Account.Distinguishes x y (table x) (table y) := by
      apply l.changes
      rw [e.result x _ (right.result (e.legal x) (l.occurs x)),
          e.result y _ (right.result (e.legal y) (l.occurs y))]
      exact ne
    exact impossible (n := n) (cut := m+2) (by omega) (by omega)
      (Account.bound recover (Census.Code.bits 8) (Census.Code.index 8)
        (by omega) (by decide) table law restricted)
  obtain ⟨x,bad⟩ := Classical.not_forall.mp early
  refine ⟨_,path x,?_⟩
  intro d h
  exact Nat.le_of_not_gt (fun lt => bad (model.later h (by omega)))

end Accelerando.V3.Scalar
