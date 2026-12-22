import Accelerando.ISA.Log

namespace Accelerando.ISA.Cursor
variable {I S E : Type} {c : Cursor I S} {event : S → I → E}
  {image other ops : List I} {a : List E} {pc j k : Nat} {s t : S}

theorem Path.safe (p : c.Path image pc s ops j t) : c.Safe s ops := by
  induction p with
  | nil => trivial
  | cons _ _ allowed _ ih => exact ⟨allowed,ih⟩

private theorem recover {get : E → I} (same : ∀ s i, get (event s i) = i) :
    (log c.step event s ops).map get = ops := by
  induction ops generalizing s <;> simp_all [log]

/-- Move a verified execution into a straight-line region of a new
    image. The event projection checks the whole instruction sequence. -/
theorem Track.replant {straight : I → Bool} {get : E → I}
    (run : c.Track event image pc s a j t)
    (regular : ∀ i, straight i → ∀ s pc, i ≠ c.ret ∧ c.next s pc i = pc+1)
    (same : ∀ s i, get (event s i) = i) (sequence : a.map get = ops)
    (line : Linear straight other k ops) :
    c.Track event other k s a (k+ops.length) t := by
  obtain ⟨xs,p,rfl⟩ := run
  rw [recover (c:=c) same] at sequence
  subst ops
  exact ⟨_,by simpa only [p.result] using line.run regular p.safe,rfl⟩

end Accelerando.ISA.Cursor
