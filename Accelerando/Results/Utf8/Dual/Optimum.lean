import Accelerando.Results.Utf8.Dual.Online
import Accelerando.Schedule.Leeway

namespace Accelerando.Utf8.Dual
open Joint
open Fresh (ready uniform Layout)

variable {s : Sluice} {p : Pool} {b r w : Nat → Nat} {q n d : Nat}

theorem forced (rate : s.Rate p) {x : Fresh.Stream}
    (yes : ∀ i, i < n → Fresh.result b w i (x i) = 1)
    (sorted : ∀ i j, i ≤ j → r i ≤ r j) (run : Challenge s r b w x n d) :
    p.frontier r w n ≤ d*p.channels :=
  Sluice.Rival.floor run rate sorted (fun _ j => j) (fun _ _ _ h => h)
    (fun i hi _ hj => Fresh.essential (yes i hi) hj)

theorem packed (c : Tuning s p) (q n : Nat) :
    c.controller.deadline ready (uniform q) n*p.channels ≤
      n*(q*p.latency) + 52*p.latency := by
  have h := c.controller.packed q n
  change _ ≤ _ + 416*p.latency/8 at h
  exact Nat.le_trans h (Nat.add_le_add_left (by omega) _)

/-- The incumbent is a real function; even the relaxed rival cannot
    sustain a shorter interval on this particular sequence of bytes. -/
theorem pointwise (proof : mismatch.Closed) (c : Tuning s p)
    (big : 512 ≤ q) (host : ∀ i, ∃ e, Layout (b i) q e)
    (x : Fresh.Stream) (valid : ∀ i, Fresh.result b (uniform q) i (x i) = 1) :
    Slope (Online c ready b (uniform q)) (Challenge s ready b (uniform q) x)
      (q*p.latency) p.channels (52*p.latency) 0 := by
  have sorted (i j : Nat) (_ : i ≤ j) : ready i ≤ ready j := Nat.le_refl _
  refine ⟨p.openLane,?_,fun run => run.included x,?_⟩
  · intro n
    have size : Large b (uniform q) n := fun i _ => ⟨big,host i⟩
    exact ⟨_,policy proof c size sorted,packed c q n⟩
  intro n d rival
  have low := forced c.rate (fun i _ => valid i) sorted rival
  rw [Pool.closed] at low
  exact low

theorem sustained (proof : mismatch.Closed) (c : Tuning s p)
    (big : 512 ≤ q) (host : ∀ i, ∃ e, Layout (b i) q e) :
    Slope (Online c ready b (uniform q))
      (Rivals s ready b (uniform q)) (q*p.latency) p.channels (52*p.latency) 0 := by
  have every := pointwise proof c big host (fun _ _ => 0) (Fresh.blank b (uniform q))
  exact ⟨every.positive,every.attain,Scheduled.included,fun run => every.lower (run _)⟩

def Serial (c : Tuning s p) (r b w : Nat → Nat) (n deadline : Nat) :=
  ∃ duration, deadline = serial r duration n ∧ ∀ i, i < n →
    Online c ready (fun _ => b i) (uniform (w i)) 1 (duration i)

/-- Pay every drain. No second outstanding caller required. -/
theorem serialPlan (proof : mismatch.Closed) (c : Tuning s p)
    (size : Large b w n) (r : Nat → Nat) :
    ∃ t, Serial c r b w n t ∧
      t*p.channels ≤ p.frontier r w n + 52*n*p.latency := by
  let a := fun i => c.controller.deadline ready (uniform (w i)) 1
  have paid (i : Nat) (_ : i < n) : a i*p.channels ≤ w i*p.latency + 52*p.latency := by
    have cost := packed c (w i) 1
    rw [Nat.one_mul] at cost
    exact cost
  rw [Nat.mul_comm 52 n,Nat.mul_assoc n]
  refine ⟨_,⟨a,rfl,?_⟩,p.drains r w paid⟩
  intro i hi
  exact policy proof c (fun _ _ => size i hi) (fun _ _ _ => Nat.le_refl _)

end Accelerando.Utf8.Dual
