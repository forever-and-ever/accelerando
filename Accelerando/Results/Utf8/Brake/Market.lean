import Accelerando.Core.Invoice
import Accelerando.Results.Utf8.Brake.Debits
import Accelerando.Results.Utf8.Switch

namespace Accelerando.Utf8.Brake.Squash
open Joint
open Fresh (ready uniform Layout)
open Dual (Challenge Rivals)

variable (z : Pitch) {s a : Sluice} {p r : Pool} {b w : Nat → Nat} {q n d : Nat}
  {x : Fresh.Stream}

/-- Quote a ready batch on different witness and rival machines.
    Give the rival every rejection at zero cost. -/
theorem invoice (proof : mismatch.Closed) (cover : (z.gear.guard s).Rate p)
    (price : a.Rate r) (unit : p.channels = r.channels)
    (large : Dual.Large b w n) (big : ∀ i, 512 ≤ w i)
    (other : Challenge a ready b w x n d) :
    ∃ t, Flight z (Pacer.eager z.gear s) b w x n t ∧
      Invoice p.channels t d ((demand w (List.range n)+z.drain)*p.latency)
        (Fresh.good b w x n*r.latency) := by
  obtain ⟨_,serve,upper⟩ := burst z proof cover large big
  obtain ⟨t,le,ok⟩ := serve x
  refine ⟨t,ok,Nat.le_trans (Nat.mul_le_mul_right _ le) upper,?_⟩
  rw [unit]
  apply Nat.le_trans (r.volume ready (Fresh.keep b w x) n)
  refine Sluice.Rival.floor other price (fun _ _ _ => Nat.le_refl _) (fun _ j => j)
    (fun _ _ _ eq => eq) ?_
  intro i _ j hj
  unfold Fresh.keep at hj
  split at hj
  · next yes => exact Fresh.essential yes hj
  omega

variable {I : Type} (xs : List I) (mass : I → Nat) {unit : Nat}
  {t d W V P R : I → Nat}

/-- No restriction on fault locations. Prices may vary by row. -/
theorem mixed (pos : 0 < unit)
    (ok : ∀ i ∈ xs, Invoice unit (t i) (d i) ((W i+Pitch.h12.drain)*P i) (V i*R i))
    (price : ∀ i ∈ xs, P i ≤ R i)
    (volume : ∀ i ∈ xs, 512 ≤ W i)
    (clean : 19*total xs mass (fun i => W i*R i) ≤ 20*total xs mass (fun i => V i*R i)) :
    10*total xs mass t ≤ 11*total xs mass d := by
  apply Invoice.market xs mass pos (show 0 < 1 by decide) ok
    (b:=1) (fun i hi => Nat.mul_le_mul_left _ (price i hi))
  have size : 512*total xs mass R ≤ total xs mass (fun i => W i*R i) := by
    rw [← total_mul]
    exact demand_mono fun i hi => Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (volume i hi))
  rw [show Pitch.h12.drain = 23 by rfl]
  omega

theorem stressed (pos : 0 < unit)
    (ok : ∀ i ∈ xs, Invoice unit (t i) (d i) ((W i+Pitch.h12.drain)*P i) (V i*R i))
    (price : ∀ i ∈ xs, 20*P i ≤ 21*R i)
    (volume : 1024*total xs mass R ≤ total xs mass (fun i => W i*R i))
    (clean : 49*total xs mass (fun i => W i*R i) ≤ 50*total xs mass (fun i => V i*R i)) :
    10*total xs mass t ≤ 11*total xs mass d := by
  apply Invoice.market xs mass pos (by decide) ok price
  rw [show Pitch.h12.drain = 23 by rfl]
  omega

/-- A single entry in the linked image: total correctness, a controller
    that works on every input, and both sustained exclusion games. -/
theorem optimum (rate : s.Rate p) (core : 8*p.channels ≤ p.latency)
    (reach : s.transit*p.channels ≤ p.latency*z.reach)
    (big : 512 ≤ q) (host : ∀ i, ∃ e, Layout (b i) q e) :
    Switch.enterAt z Dual.base = Brake.run z ∧
    Implements (validator z) (X86.SysV.Slice.function answer) ∧
    Slope (Served z (Pacer.eager z.gear s) b (uniform q)) (Rivals s ready b (uniform q))
      (q*p.latency) p.channels (z.drain*p.latency) 0 ∧
    ∀ data : Fresh.Stream, (∀ i, Fresh.result b (uniform q) i (data i) = 1) →
      Slope (Served z (Pacer.eager z.gear s) b (uniform q))
        (Challenge s ready b (uniform q) data) (q*p.latency) p.channels (z.drain*p.latency) 0 :=
  ⟨Switch.brakeSame z,Brake.correct z,peak z mismatch.unsat rate core reach big host,
    saturation z mismatch.unsat rate core reach big host⟩

end Accelerando.Utf8.Brake.Squash
