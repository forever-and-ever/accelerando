import Accelerando.Results.Utf8.Cohort

namespace Accelerando.Utf8.Fresh
open Joint X86.SysV Zen2.Weir

variable {p : Pool} {b r w : Nat → Nat} {q n d : Nat}

/-- A controller with a shared, in-order retirement budget. -/
structure Online (s : p.Scale 9) (h : p.channels ≤ 16) (r b w : Nat → Nat) (n d : Nat) :
    Prop where
  correct : Implements validator (Slice.function answer)
  inhabited : ∃ tr, Actual b w n tr
  acts : ∃ plan fills, Directs ((route s h).marshal sheet) r w n plan fills ∧
    Quarters .front (fun i => sheet (w i))
      (fun i => (route s h).time r w i (sheet (w i))) plan n d 150 5 ∧
    ∀ tr, Actual b w n tr → Dock p supply r w (lower b tr) n d plan fills

variable {s : p.Scale 9} {h : p.channels ≤ 16}

theorem Online.included (run : Online s h r b w n d) : Rivals p r b w n d := by
  obtain ⟨tr,actual⟩ := run.inhabited
  obtain ⟨plan,fills,_,_,ok⟩ := run.acts
  exact fun x => ⟨_,_,(ok tr actual).pool,enough b w x n⟩

theorem policy (proof : mismatch.Closed) (s : p.Scale 9) (h : p.channels ≤ 16)
    (size : Large b w n) (sorted : ∀ i j, i ≤ j → r i ≤ r j) :
    Online s h r b w n ((route s h).deadline r w n) := by
  have ok := implements proof
  obtain ⟨tr,actual⟩ := size.inhabited ok
  refine ⟨ok,⟨tr,actual⟩,_,_,(route s h).follows sheet r w n sorted,?_,?_⟩
  · refine (route s h).quarters r w (score:=fun i => sheet (w i)) (age:=15)
      (admitTrace proof s h size actual) ?_ (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)
    intro i hi
    exact Motif.retire _ (Nat.le_trans (by decide) (size i hi).1)
  intro tr run
  exact (route s h).assemble r w (score:=fun i => sheet (w i))
    (admitTrace proof s h size run) (fun _ _ => rfl)

/-- The same machine handles arbitrary arrivals, without a horizon. -/
theorem regret (proof : mismatch.Closed) (s : p.Scale 9) (h : p.channels ≤ 16)
    (size : Large b w n) (sorted : ∀ i j, i ≤ j → r i ≤ r j) :
    ∃ t, Online s h r b w n t ∧
      ∀ d, Rivals p r b w n d →
        t*p.channels ≤ d*p.channels + (23*p.latency + 200*p.latency/9) := by
  refine ⟨_,policy proof s h size sorted,fun d rival => ?_⟩
  exact Nat.le_trans ((route s h).regret r w n) (Nat.add_le_add_right (limit sorted rival) _)

end Accelerando.Utf8.Fresh
