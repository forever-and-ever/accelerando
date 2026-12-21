import Accelerando.Results.Utf8.Optimum
import Accelerando.Schedule.Manifest

namespace Accelerando.Utf8.Fresh
open Joint X86.SysV Zen2.Weir

/-- Admission to a specified controller, not merely existence of an
    offline schedule. A different schedule cannot pay for its issues. -/
structure Online (p : Pool) (m : Marshal p Port) (r b w : Nat → Nat) (n d : Nat) : Prop where
  correct : Implements validator (Slice.function answer)
  inhabited : ∃ tr, Actual b w n tr
  acts : ∃ plan fills, Directs m r w n plan fills ∧ ∀ tr, Actual b w n tr →
    Dock p supply r w (lower b tr) n d plan fills

variable {p : Pool} {m : Marshal p Port} {b r w : Nat → Nat} {q n d : Nat}

theorem Online.witness (h : Online p m r b w n d) : Witness p r b w n d := by
  obtain ⟨plan,fills,_,ok⟩ := h.acts
  exact ⟨h.correct,h.inhabited,plan,fills,ok⟩

theorem policy (proof : mismatch.Closed) (s : p.Scale 9) (h : p.channels ≤ 32)
    (size : Large b w n) (sorted : ∀ i j, i ≤ j → r i ≤ r j) :
    Online p ((route s h).marshal sheet) r b w n ((route s h).deadline r w n) := by
  have ok := implements proof
  refine ⟨ok,size.inhabited ok,_,_,(route s h).follows sheet r w n sorted,?_⟩
  intro tr actual
  exact (route s h).assemble r w (score:=fun i => sheet (w i))
    (admitTrace proof s h size actual) (fun _ _ => rfl)

/-- The same machine handles arbitrary arrivals, without a horizon. -/
theorem regret (proof : mismatch.Closed) (s : p.Scale 9) (h : p.channels ≤ 32)
    (size : Large b w n) (sorted : ∀ i j, i ≤ j → r i ≤ r j) :
    ∃ t, Online p ((route s h).marshal sheet) r b w n t ∧
      ∀ d, Rivals p r b w n d →
        t*p.channels ≤ d*p.channels + (45*p.latency + 400*p.latency/9) := by
  refine ⟨_,policy proof s h size sorted,fun d rival => ?_⟩
  exact Nat.le_trans ((route s h).regret r w n) (Nat.add_le_add_right (limit sorted rival) _)

theorem sustained (proof : mismatch.Closed) (s : p.Scale 9) (h : p.channels ≤ 32)
    (big : 128 ≤ q) (host : ∀ i, ∃ e, Layout (b i) q e) :
    Slope (Online p ((route s h).marshal sheet) ready b (uniform q))
      (Rivals p ready b (uniform q)) (q*p.latency) p.channels (400*p.latency/9) 0 := by
  have frame := optimum proof s h big host
  refine ⟨p.openLane,?_,fun run => run.witness.included,frame.lower⟩
  intro n
  have size : Large b (uniform q) n := fun i _ => ⟨big,host i⟩
  have sorted (i j : Nat) (_ : i ≤ j) : ready i ≤ ready j := Nat.le_refl _
  exact ⟨_,policy proof s h size sorted,(route s h).packed q n⟩

/-- A single invocation, no amortization or independent contexts. -/
theorem oneCall (proof : mismatch.Closed) (s : p.Scale 9) (h : p.channels ≤ 32)
    (big : 445 ≤ q) {b : Nat} {e : Slice.Entry} (host : Layout b q e) :
    ∃ t, Online p ((route s h).marshal sheet) ready (fun _ => b) (uniform q) 1 t ∧
      ∀ d, Rivals p ready (fun _ => b) (uniform q) 1 d → 10*t ≤ 11*d := by
  have frame := sustained proof s h (q:=q) (b:=fun _ => b) (by omega) (fun _ => ⟨e,host⟩)
  obtain ⟨t,ran,_,upper⟩ := frame.tight 1
  refine ⟨t,ran,fun d rival => ?_⟩
  have low := frame.lower rival
  rw [Nat.one_mul] at upper low
  have grow := Nat.mul_le_mul_right p.latency big
  apply Nat.le_of_mul_le_mul_right _ p.openLane
  rw [Nat.mul_assoc,Nat.mul_assoc]
  omega

end Accelerando.Utf8.Fresh
