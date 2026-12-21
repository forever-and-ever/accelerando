import Accelerando.Results.Utf8.Circuit
import Accelerando.Transport.Isolate

namespace Accelerando.Utf8

private theorem branches {p : Prop} [Decidable p] {a b : Prop} :
    (if p then a else b) ↔ (p ∧ a) ∨ (¬p ∧ b) := by
  by_cases h : p <;> simp [h]

theorem checked : Query := by
  intro c b a x
  unfold alarm correction masks high low current gate gateTail
  simp only [branches]
  unfold Byte at *
  bv_decide

isolate_cnf checked as mismatch

theorem laneOfUnsat (unsat : mismatch.Closed) : LaneLaw := reduce (mismatch.sound unsat)
theorem laneLaw : LaneLaw := laneOfUnsat mismatch.unsat

end Accelerando.Utf8
