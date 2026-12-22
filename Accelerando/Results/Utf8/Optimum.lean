import Accelerando.Results.Utf8.Online

namespace Accelerando.Utf8.Fresh
open Joint X86.SysV

variable {p : Pool} {b : Nat → Nat} {q : Nat}

/-- Per valid stream. The comparison is against the rival's execution
    on these very bytes, not its worst case over equal lengths. -/
theorem pointwise (proof : mismatch.Closed) (s : p.Scale 9) (h : p.channels ≤ 16)
    (big : 80 ≤ q) (host : ∀ i, ∃ e, Layout (b i) q e)
    (x : Stream) (valid : ∀ i, result b (uniform q) i (x i) = 1) :
    Slope (Online s h ready b (uniform q)) (Challenge p ready b (uniform q) x)
      (q*p.latency) p.channels (200*p.latency/9) 0 := by
  have sorted (i j : Nat) (_ : i ≤ j) : ready i ≤ ready j := Nat.le_refl _
  refine ⟨p.openLane,?_,fun run => run.included x,?_⟩
  · intro n
    have size : Large b (uniform q) n := fun i _ => ⟨big,host i⟩
    exact ⟨_,policy proof s h size sorted,(route s h).packed q n⟩
  intro n d rival
  have low := forced (fun i _ => valid i) sorted rival
  rw [Pool.closed] at low
  exact low

theorem sustained (proof : mismatch.Closed) (s : p.Scale 9) (h : p.channels ≤ 16)
    (big : 80 ≤ q) (host : ∀ i, ∃ e, Layout (b i) q e) :
    Slope (Online s h ready b (uniform q))
      (Rivals p ready b (uniform q)) (q*p.latency) p.channels (200*p.latency/9) 0 := by
  have every := pointwise proof s h big host (fun _ _ => 0) (blank b (uniform q))
  exact ⟨every.positive,every.attain,Online.included,fun run => every.lower (run _)⟩

/-- A single invocation, no amortization or independent contexts. -/
theorem oneCall (proof : mismatch.Closed) (s : p.Scale 9) (h : p.channels ≤ 16)
    (big : 223 ≤ q) {b : Nat} {e : Slice.Entry} (host : Layout b q e) :
    ∃ t, Online s h ready (fun _ => b) (uniform q) 1 t ∧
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
