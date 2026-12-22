import Accelerando.Models.V3.Weights

namespace Accelerando.V3.Scalar
open Cone Puncture Joint

variable {n d p : Nat} {Y S : Type} {result : Input n → Y} {c : Contract S}
    {e : Experiment c result} {q : Behavior S Trace}

/-- A free side channel for the controller, in addition to the
    arbitrary extra input available at each binary join. -/
structure Paths (d p : Nat) (e : Experiment c result) (q : Behavior S Trace)
    extends Sample e q where
  label : Input n → Fin p
  skeleton : ∀ x y, label x = label y → Account.Same d x y (toSample.book x) (toSample.book y)
  separates : ∀ x y, label x = label y → Puncture.Agree (toSample.book x).anchors x y →
    e.extract (final x) ≠ e.extract (final y) →
    (toSample.book x).roots.answer.Rift ((toSample.book x).moved x y) (toSample.book y).roots.answer

def limited (e : Experiment c result) (d p : Nat) (q : Behavior S Trace) :=
  Nonempty (Paths d p e q)

theorem label_cost (e : Experiment c result) (recover : Recovers result) (m : Issue)
    (size : n ≤ 16) (positive : 0 < n) (short : 2^d < Scalar.demand m n)
    (l : Paths d p e q) (ok : Implements q c) (early : (clock m).Within c q d) :
    256^8 ≤ p*8^(n-2) := by
  refine Account.variety (d := d) recover (Census.Code.bits 8) (Census.Code.index p)
    (Census.Code.index 8) positive (by decide) l.book l.label ?_ ?_
  · intro x y key
    refine ⟨l.skeleton x y key,fun eq ne => l.separates x y key eq ?_⟩
    rwa [l.right ok x,l.right ok y]
  intro x
  obtain ⟨plan,legal,paid,done⟩ := early _ (l.run x)
  have h := behind m legal done
  refine ⟨_,(Script.valid paid (elapsed_le.mpr done)).output,?_⟩
  exact fun j => ⟨_,tariff_valid size h (l.width x) j,
    Nat.lt_of_lt_of_le short (threshold h (l.width x) j)⟩

theorem variety (e : Experiment c result) (recover : Recovers result) (m : Issue)
    (size : n ≤ 16) (positive : 0 < n) (short : 2^d < Scalar.demand m n)
    (few : p*8^(n-2) < 256^8) :
    (clock m).Exclusion c (limited e d p) (d+1) := by
  rintro q ⟨l⟩ right _
  by_cases early : (clock m).Within c q d
  · exact False.elim (Nat.not_le_of_gt few
      (label_cost e recover m size positive short l right early))
  obtain ⟨t,h⟩ := Classical.not_forall.mp early
  obtain ⟨run,no⟩ := Classical.not_imp.mp h
  refine ⟨t,run,fun k paid => Nat.lt_of_not_ge fun le => ?_⟩
  exact no ((clock m).later paid le)

end Accelerando.V3.Scalar
