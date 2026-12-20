import Accelerando.Bounds.Resist
import Accelerando.Models.V3.Hedge

namespace Accelerando.V3.Anvil
open AArch64.Anvil

def pair (four three : Nat) := 10 ≤ four ∧ 11 ≤ three ∧ (11 ≤ four ∨ 12 ≤ three)

namespace Hedge

variable {x y : Desk} {S A B : Type} {q : Scalar.Rival 16 S A B}
    {input : Scalar.Input 16}

theorem alone (h : Issued y 10 3) (fit : Paid y q input 10 0) :
    q.Deficit input 10 18 y.served := by
  refine ⟨fit.reads,fit.count h.jobs,fun j => ?_⟩
  exact ⟨_,((q.output input).pay (single_margin h (by decide) j) input).later fit.deadline,
    shortage h j⟩

theorem together (h : Issued x 10 4) (other : Issued y 11 3)
    (same : x.events = y.events) (first : Paid x q input 10 0)
    (second : Paid y q input 11 0) :
    q.Deficit input 11 18 x.served := by
  have cost : (q.output input).ready (skyline x y) ≤ 11 :=
    Nat.le_trans ((q.output input).span x.reply y.reply 1)
      (Nat.max_le.mpr ⟨Nat.succ_le_succ first.deadline,second.deadline⟩)
  refine ⟨first.reads,first.count h.jobs,fun j => ?_⟩
  obtain ⟨w,margin,short⟩ := incompatible h other same j
  exact ⟨w,((q.output input).pay margin input).later cost,short⟩

end Hedge

/-- Neither the input nor the code is allowed to change when only
    the result bandwidth changes. The entire placement may change. -/
theorem collision {S Y : Type} {target : Scalar.Input 16 → Y}
    (useful : Puncture.Recovers target)
    (p : Machine 16 S (Fin 8) (Fin 2)) (initial : File S) (answer : S → Y)
    (ok : ∀ x, answer (run x p initial).value = target x) :
    ∃ x, ∀ four three, meets .ports (run x p initial).path four →
      triad (run x p initial).path three → pair four three := by
  have recover : Puncture.Recovers (fun x => answer ((compile p initial).run x)) := by
    simpa only [correct,ok] using useful
  obtain ⟨x,deny⟩ := Spur.Program.resist (k := 18) (Census.Code.bits 8)
    (Census.Code.index _) (Census.Code.index _) (by decide) answer recover (by decide +kernel)
  refine ⟨x,fun four three base slow => ?_⟩
  have first : 10 ≤ four := by
    apply Nat.le_of_not_gt
    intro early
    obtain ⟨u,h⟩ := passes (by decide) (by decide +kernel)
      (later base (b := 9) (by omega))
    exact deny _ u (h.pad (Nat.le_refl _) (by decide))
  have second : 11 ≤ three := by
    apply Nat.le_of_not_gt
    intro early
    obtain ⟨plan,run,quota,live⟩ := triad.later slow (k := 10) (by omega)
    exact deny _ _ (Hedge.alone ⟨run,quota⟩ (execute run live))
  refine ⟨first,second,?_⟩
  by_cases e : 11 ≤ four
  · exact .inl e
  by_cases f : 12 ≤ three
  · exact .inr f
  obtain ⟨a,fast,go⟩ := later base (b := 10) (by omega)
  obtain ⟨b,price,quota,ok⟩ := triad.later slow (k := 11) (by omega)
  exact False.elim (deny _ _ (Hedge.together ⟨fast,fun t => fast.legal.resources .result t⟩
    ⟨price,quota⟩ rfl (execute fast go) (execute price ok)))

end Accelerando.V3.Anvil
