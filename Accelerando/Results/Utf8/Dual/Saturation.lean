import Accelerando.Results.Utf8.Dual.Interlock

namespace Accelerando.Utf8.Dual
open Joint
open Fresh (Layout ready uniform)

variable {s : Sluice} {p : Pool} {b r w : Nat → Nat} {q n d : Nat}

abbrev Eager (s : Sluice) := Adaptive (Pacer.eager gear s)

theorem guardPrice (rate : s.Rate p) :
    (gear.guard s).Rate p ↔
      8*p.channels ≤ p.latency ∧ s.transit*p.channels ≤ p.latency*40 :=
  Gear.covered rate

theorem burst (proof : mismatch.Closed) (rate : (gear.guard s).Rate p)
    (size : Large b w n) :
    Eager s ready b w n ((Pacer.eager gear s).horizon 52 ready w n) ∧
      (Pacer.eager gear s).horizon 52 ready w n * p.channels ≤
        (demand w (List.range n)+52)*p.latency := by
  obtain ⟨_,rule,tight⟩ := rate.tight
  exact ⟨interlock proof _ size (fun _ _ _ => Nat.le_refl _),
    (Pacer.phase rate rule tight).burst 52 w n⟩

/-- The envelope is a predicate on the *ratio*, not its representation.
    The controller makes no use of the rate certificate. -/
theorem saturation (proof : mismatch.Closed) (rate : s.Rate p)
    (core : 8*p.channels ≤ p.latency) (reach : s.transit*p.channels ≤ p.latency*40)
    (big : 512 ≤ q) (host : ∀ i, ∃ e, Layout (b i) q e)
    (x : Fresh.Stream) (valid : ∀ i, Fresh.result b (uniform q) i (x i) = 1) :
    Slope (Eager s ready b (uniform q)) (Challenge s ready b (uniform q) x)
      (q*p.latency) p.channels (52*p.latency) 0 := by
  have price := (guardPrice rate).mpr ⟨core,reach⟩
  refine ⟨p.openLane,?_,fun run => run.included x,?_⟩
  · intro n
    have size : Large b (uniform q) n := fun i _ => ⟨big,host i⟩
    obtain ⟨run,limit⟩ := burst proof price size
    have count : demand (uniform q) (List.range n) = n*q := by
      simp [demand,List.map_const',List.sum_replicate_nat]
    rw [count,Nat.add_mul,Nat.mul_assoc] at limit
    exact ⟨_,run,limit⟩
  intro n d rival
  have low := forced rate (fun i _ => valid i) (fun _ _ _ => Nat.le_refl _) rival
  rw [Pool.closed] at low
  exact low

theorem peak (proof : mismatch.Closed) (rate : s.Rate p)
    (core : 8*p.channels ≤ p.latency) (reach : s.transit*p.channels ≤ p.latency*40)
    (big : 512 ≤ q) (host : ∀ i, ∃ e, Layout (b i) q e) :
    Slope (Eager s ready b (uniform q)) (Rivals s ready b (uniform q))
      (q*p.latency) p.channels (52*p.latency) 0 := by
  have every := saturation proof rate core reach big host (fun _ _ => 0) (Fresh.blank b (uniform q))
  exact ⟨every.positive,every.attain,Scheduled.included,fun run => every.lower (run _)⟩

def Isolated (s : Sluice) (r b w : Nat → Nat) (n deadline : Nat) :=
  ∃ duration, deadline = serial r duration n ∧ ∀ i, i < n →
    Eager s ready (fun _ => b i) (uniform (w i)) 1 (duration i)

/-- The caller may wait for every retirement. For a slower core or
    longer transit use the augmented price only for our own schedule. -/
theorem isolatedMix (proof : mismatch.Closed) (rate : (gear.guard s).Rate p)
    (size : Large b w n) (sorted : ∀ i j, i ≤ j → r i ≤ r j) :
    ∃ t, Isolated s r b w n t ∧ Against p r b w n t (52*n) := by
  let a := fun i => (Pacer.eager gear s).horizon 52 ready (uniform (w i)) 1
  have run (i : Nat) (hi : i < n) := burst proof rate (n:=1)
    (b:=fun _ => b i) (w:=uniform (w i)) (fun _ _ => size i hi)
  have paid (i : Nat) (hi : i < n) : a i*p.channels ≤ w i*p.latency+52*p.latency := by
    rw [← Nat.add_mul]
    exact (run i hi).2
  refine ⟨_,⟨a,rfl,fun i hi => (run i hi).1⟩,against sorted ?_⟩
  rw [Nat.mul_comm 52 n,Nat.mul_assoc n]
  exact p.drains r w paid

/-- All service parameters are universally quantified. Neither
    applicability nor the existence of a finite price is assumed. -/
theorem response (proof : mismatch.Closed) (s : Sluice) (size : Large b w n)
    (sorted : ∀ i j, i ≤ j → r i ≤ r j) :
    ∃ p t, (gear.guard s).Rate p ∧ Isolated s r b w n t ∧
      ∀ {q : Pool}, s.Rate q → ∀ x d, Challenge s r b w x n d →
        Pool.Leeway p q t d (Fresh.good b w x n) (Fresh.bad b w x n + 52*n) := by
  obtain ⟨p,price⟩ := gear.price s
  obtain ⟨t,run,bound⟩ := isolatedMix proof price size sorted
  exact ⟨p,t,price,run,fun {_} base => bound base (Gear.surcharge price base)⟩

end Accelerando.Utf8.Dual
