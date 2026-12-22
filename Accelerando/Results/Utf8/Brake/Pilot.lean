import Accelerando.Results.Utf8.Brake.Resolve
import Accelerando.Schedule.Echo

namespace Accelerando.Utf8.Brake.Squash
open Joint Zen2 Zen2.Weir X86.SysV
open Fresh (ready)
open Dual (pairs)

variable (z : Pitch) {s : Sluice} (v : Pacer z.gear s)
  (b w : Nat → Nat) (x : Fresh.Stream)

def cuts (i : Nat) := cutAt (b i) (w i) (x i)
def widths (i : Nat) := lines z (w i) (cuts b w x i)
def traces (i : Nat) := physical z (b i) (w i) (cuts b w x i)
def scores (i : Nat) := chart z (w i) (cuts b w x i)

def clocks := v.embed z.room 24 ready (widths z b w x) (scores z b w x)
def plans := v.work z.room 24 ready (widths z b w x) (scores z b w x)
def launch (k : Pool.Key) := v.send z.room 24 ready (widths z b w x) (k.1,ordinal w k.1 k.2)
def pilots (big : ∀ i, 512 ≤ w i) := fun i => controller z (b i) (w i) (big i)
def pilotsAt (big : ∀ i, 512 ≤ w i) := Cutover.origin (pilots z b w big) (cuts b w x)
def signals (big : ∀ i, 512 ≤ w i) := Cutover.pulse (pilots z b w big) (cuts b w x) v.clock

variable {b w x} (big : ∀ i, 512 ≤ w i)

theorem driven (t i : Nat) :
    Cutover.drive (pilots z b w big) v.clock.live (signals z v b w x big) t i =
    if v.clock.live t then
      if pilotsAt z b w x big i ≤ v.clock.count t then
        some (Dispatch.record (scores z b w x i)
          (Dual.lower b w (traces z b w x) i) 8 (widths z b w x i)
          (v.clock.count t-pilotsAt z b w x big i))
      else none
    else none :=
  Cutover.follows _ _ _ (fun i => bound _ _ (big i)) t i

theorem timed (i t : Nat) :
    (clocks z v b w x i).atTick t =
      v.clock.atTick (pilotsAt z b w x big i + (scores z b w x i).clock.atTick t) :=
  v.embedded z.room 24 _ (fun _ => rfl) _ i t

theorem launched (i j : Nat) :
    launch z v b w x (i,j) =
      v.clock.atTick (pilotsAt z b w x big i + (Dual.slot (w i) j+1)*8) :=
  v.sent z.room 24 _ (fun _ => rfl) _ _

def fails (b w : Nat → Nat) (x : Fresh.Stream) (i j : Nat) :=
  ¬ Dual.surveyed (offset (b i) (x i)) (w i*64) j

theorem sensor :
    Cutover.Emits (pilots z b w big) v.clock.live (fails b w x) (signals z v b w x big) := by
  apply Cutover.generate
  refine ⟨fun i => bound _ _ (big i),?_,?_,fun i j => verdict (b i) (big i)⟩
  · intro i j _
    change 0 < poll z (w i) j
    unfold poll stretch
    omega
  intro i j k lt _
  change poll z (w i) j < poll z (w i) k
  unfold poll stretch
  omega

theorem closed (ys : Cutover.Verdicts) :
    Cutover.Emits (pilots z b w big) v.clock.live (fails b w x) ys ↔
      ys = signals z v b w x big :=
  ⟨fun h => Cutover.unique _ h (sensor z v big),fun eq => eq.symm ▸ sensor z v big⟩

/-- The only data-dependent input to the driver is a failed test,
    arriving at the branch's release edge, never the issue tick. -/
theorem feedback (i j t : Nat) :
    signals z v b w x big i t = some j ↔
    j < pairs (w i) ∧ j ≤ cuts b w x i ∧
    (¬ Dual.surveyed (offset (b i) (x i)) (w i*64) j) ∧
    (clocks z v b w x i).atTick (46+15*(j+1)) = t := by
  have ready (lt : j < pairs (w i)) (seen : j ≤ cuts b w x i) :
      (clocks z v b w x i).atTick (46+15*(j+1)) =
        v.clock.atTick (pilotsAt z b w x big i + poll z (w i) j) := by
    rw [timed z v big]
    unfold scores
    rw [resolution z (big i) lt seen]
  change (if cuts b w x i < pairs (w i) ∧
    v.clock.atTick (pilotsAt z b w x big i + poll z (w i) (cuts b w x i)) = t
    then some (cuts b w x i) else none) = some j ↔ _
  constructor
  · intro e
    split at e
    · next h =>
        obtain rfl := Option.some.inj e
        exact ⟨h.1,Nat.le_refl _,(verdict _ (big i) h.1 (Nat.le_refl _)).mpr rfl,
          (ready h.1 (Nat.le_refl _)).trans h.2⟩
    contradiction
  rintro ⟨lt,seen,bad,time⟩
  have eq : j = cuts b w x i := (verdict _ (big i) lt seen).mp bad
  rw [ready lt seen] at time
  rw [← eq,if_pos ⟨lt,time⟩]

variable {n : Nat}

include big in
theorem identifies (proof : mismatch.Closed) {tr : Fresh.Traces} (run : Runs z b w x n tr)
    (i : Nat) (hi : i < n) :
    tr i = route z (b i*64) (w i*64) (cuts b w x i) := by
  obtain ⟨e,t,⟨ok,ptr,len⟩,vals,ran⟩ := run i hi
  have := big i
  obtain ⟨k,stop,trace⟩ := (machine z proof).2 ok ran (by omega)
  rw [ptr,len,vals] at stop
  rw [trace,ptr,len,stop.unique (checked _ _ this)]
  rfl

include big in
theorem erasure (proof : mismatch.Closed) {tr normal : Fresh.Traces}
    (run : Runs z b w x n tr) (blank : Runs z b w (fun _ _ => 0) n normal) (i : Nat) (hi : i < n) :
    Projection (tr i) (traces z b w x i) (normal i) := by
  rw [identifies z big proof run i hi,identifies z big proof blank i hi]
  have full : cuts b w (fun _ _ => 0) i = pairs (w i) :=
    clear (big i) (Fresh.blank b w i)
  rw [full]
  exact projection z _ (big i) (bound _ _ (big i))

end Accelerando.Utf8.Brake.Squash
