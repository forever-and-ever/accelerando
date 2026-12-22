import Accelerando.Bounds.Resist
import Accelerando.Models.V3.Hedge

namespace Accelerando.V3.Anvil
open AArch64.Anvil

def pair (four three : Nat) := 10 ≤ four ∧ 11 ≤ three ∧ (11 ≤ four ∨ 12 ≤ three)

namespace Hedge

variable {x y : Desk} {S A B : Type} {q : Scalar.Rival 16 S A B}
    {input : Scalar.Input 16} {d e u v k : Nat}

theorem alone (h : Issued y e 3) (fit : Paid y q input v 0)
    (len : (q.path input).length ≤ k) (early : v ≤ 10) :
    q.Deficit input 10 k y.served := by
  refine ⟨fit.reads,len,fun j => ?_⟩
  exact ⟨_,((q.output input).pay (single_margin h (by decide) j) input).later
    (Nat.le_trans fit.deadline early), shortage h j⟩

theorem together (h : Issued x d 4) (other : Issued y e 3)
    (same : x.events = y.events) (first : Paid x q input u 0)
    (second : Paid y q input v 0) (len : (q.path input).length ≤ k)
    (fast : u ≤ 10) (early : v ≤ 11) :
    q.Deficit input 11 k x.served := by
  have cost : (q.output input).ready (skyline x y) ≤ 11 :=
    Nat.le_trans ((q.output input).span x.reply y.reply 1)
      (Nat.max_le.mpr ⟨Nat.succ_le_succ (Nat.le_trans first.deadline fast),
        Nat.le_trans second.deadline early⟩)
  refine ⟨first.reads,len,fun j => ?_⟩
  obtain ⟨w,margin,short⟩ := incompatible h other same j
  exact ⟨w,((q.output input).pay margin input).later cost,short⟩

/-- Only one schedule has to account for the decisions on the path.
    The result deadline is independent of the last job. -/
theorem resist (deny : ∀ t r, ¬ q.Deficit input t k r)
    (h : Issued x d 4) (other : Issued y e 3) (same : x.events = y.events)
    (first : Paid x q input u 0) (second : Paid y q input v 0)
    (count : u ≤ 10 ∨ v ≤ 10 → (q.path input).length ≤ k) :
    pair u v := by
  have four : 10 ≤ u := by
    apply Nat.le_of_not_gt
    intro small
    exact deny 9 _ (Scalar.deficit (by decide) (by decide +kernel)
      h.jobs x.fits first.reads (count (.inl (by omega))) (Nat.le_trans first.deadline (by omega)))
  have three : 11 ≤ v := Nat.le_of_not_gt fun small =>
    deny _ _ (alone other second (count (.inr (by omega))) (by omega))
  refine ⟨four,three,?_⟩
  by_cases pass : 11 ≤ u
  · exact .inl pass
  refine .inr (Nat.le_of_not_gt fun small => ?_)
  exact deny _ _ (together h other same first second (count (.inl (by omega))) (by omega) (by omega))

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
  obtain ⟨a,fast,go⟩ := base
  obtain ⟨b,price,quota,ok⟩ := slow
  have left := execute fast go
  have right := execute price ok
  apply Hedge.resist deny ⟨fast,fun t => fast.legal.resources .result t⟩
    ⟨price,quota⟩ rfl left right
  rintro (short|short)
  · exact Nat.le_trans (left.count fast) (by omega)
  exact Nat.le_trans (right.count price) (by omega)

end Accelerando.V3.Anvil
