import Accelerando.ISA.AArch64.Inventory
import Accelerando.Models.V3.Transport

namespace Accelerando.V3.Anvil
open AArch64.Anvil Spur

def generated {n c : Nat} {V S A : Type} : Signal n c V S A → Prop
  | .gate .. => True
  | _ => False

variable {n i d bound : Nat} {t : Table n} {x : Scalar.Input n} {S A B : Type}
    {r : File S} {a : File Nat} {s : Terms n 8 (BitVec 8) S A}

def Available (s : Terms n 8 (BitVec 8) S A) (a : File Nat) (d : Nat)
    (z : Signal n 8 (BitVec 8) S A) := ∃ j, a j ≤ d ∧ s j = z

def Frozen (t : Table n) (bound d i : Nat) (es : List (Op n)) :=
  ∀ j, i ≤ j → j < i+es.length → bound ≤ j → d ≤ t.issued j

theorem Frozen.tail {e : Op n} {es : List (Op n)} (h : Frozen t bound d i (e::es)) :
    Frozen t bound d (i+1) es := by
  intro j lo hi
  exact h j (by omega) (by rw [List.length_cons]; omega)

private theorem residue {e : Op n} {es : List (Op n)}
    {v z : Signal n 8 (BitVec 8) S A} {j : Reg}
    (dest : e.dst = [j]) (lock : Frozen t bound d i (e::es))
    (h : Available (put j v s) (t.advance i e a) d z) :
    Available s a d z ∨ i < bound ∧ z = v := by
  obtain ⟨u,paid,atReg⟩ := h
  simp only [Table.advance,dest,List.mem_singleton] at paid
  rw [put] at atReg
  by_cases eq : u = j
  · rw [if_pos eq] at paid atReg
    refine .inr ⟨Nat.lt_of_not_ge fun late => ?_,atReg.symm⟩
    have last := lock i (Nat.le_refl _) (by rw [List.length_cons]; omega) late
    have pos : 0 < latency e.form := by cases e.form <;> decide
    omega
  rw [if_neg eq] at paid atReg
  exact .inl ⟨u,paid,atReg⟩

/-- Later branches may select any old value. They cannot complete
    a fresh gate after the last presentation capable of meeting d. -/
theorem shelf (p : Machine n S A B) (values : holds s x r)
    (lock : Frozen t bound d i (run x p r).path)
    (valid : t.allows d i a (run x p r).path)
    (gate : generated ((lower p i s).output x)) :
    Available s a d ((lower p i s).output x) ∨
      (lower p i s).output x ∈ (skim bound x p i s).gates := by
  induction p generalizing i s a r with
  | ret j => exact .inl ⟨j,valid.1 _ List.mem_cons_self,rfl⟩
  | load g next ih =>
    simp only [run,Execution.prepend] at lock valid
    rw [lower] at gate ⊢
    rcases ih (values.load g i) lock.tail valid.2 gate with avail|new
    · obtain ⟨u,paid,old⟩ := avail
      rw [Read.assign,putPair,put] at old
      split at old
      · exact False.elim ((congrArg generated old).mpr gate)
      next first =>
        rw [put] at old
        split at old
        · exact False.elim ((congrArg generated old).mpr gate)
        next second =>
          refine .inl ⟨u,?_,old⟩
          simpa [Table.advance,Read.event,first,second] using paid
    by_cases early : i < bound
    · exact .inr (by simp [skim,early,Book.load,new])
    rw [closed (by omega)] at new
    contradiction
  | op g next ih =>
    simp only [run,Execution.prepend] at lock valid
    rw [lower] at gate ⊢
    rcases ih (values.op g) lock.tail valid.2 gate with avail|new
    · rw [Gate.assign] at avail
      rcases residue rfl lock avail with done|⟨early,hit⟩
      · exact .inl done
      exact .inr (by rw [skim,if_pos early]; exact List.mem_cons.mpr (.inl
        (by simpa [Gate.assign,put] using hit)))
    by_cases early : i < bound
    · exact .inr (by simp [skim,early,Book.gate,new])
    rw [closed (by omega)] at new
    contradiction
  | fuse g next ih =>
    simp only [run,Execution.prepend] at lock valid
    rw [lower] at gate ⊢
    rcases ih (values.fuse g) lock.tail valid.2 gate with avail|new
    · rw [Compound.assign] at avail
      rcases residue rfl lock avail with done|⟨early,hit⟩
      · exact .inl done
      exact .inr (by rw [skim,if_pos early]; exact List.mem_cons.mpr (.inl
        (by simpa [Compound.assign,put] using hit)))
    by_cases early : i < bound
    · exact .inr (by simp [skim,early,Book.gate,new])
    rw [closed (by omega)] at new
    contradiction
  | test l v pick next ih =>
    simp only [run,Execution.prepend] at lock valid
    simp only [lower,Program.output,values l,values v] at gate ⊢
    rcases ih _ values lock.tail valid.2 gate with avail|new
    · exact .inl avail
    by_cases early : i < bound
    · exact .inr (by simp [skim,early,Book.fork,values l,values v,new])
    rw [closed (by omega)] at new
    contradiction

end Accelerando.V3.Anvil
