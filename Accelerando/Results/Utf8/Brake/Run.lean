import Accelerando.Results.Utf8.Brake.Admission
import Accelerando.Results.Utf8.Brake.Machine
import Accelerando.Schedule.Salvo

namespace Accelerando.Utf8.Brake
open Joint Zen2 Zen2.Weir X86.SysV
open Dual (pairs slot depth surveyed)

private instance (a : Stream) (n i : Nat) : Decidable (surveyed a n i) := by
  unfold surveyed Seen Stencil.Band good
  infer_instance

def checkpoints (a : Stream) (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let i := checkpoints a n k
    if i = k ∧ surveyed a n k then k+1 else i

def offset (b : Nat) (x : Fresh.Data) : Stream := fun j => x (b*64+j)

def cutAt (b q : Nat) (x : Fresh.Data) := checkpoints (offset b x) (q*64) (pairs q)

variable (z : Pitch)

def bill (b q : Nat) (x : Fresh.Data) := charge z q (cutAt b q x)

theorem checked (b : Nat) {q : Nat} (x : Fresh.Data) (big : 512 ≤ q) :
    Stops (offset b x) (q*64) (cutAt b q x) := by
  let a := offset b x
  have run (k : Nat) :
      let j := checkpoints a (q*64) k
      j ≤ k ∧ (∀ i, i < j → surveyed a (q*64) i) ∧ (j < k → ¬ surveyed a (q*64) j) := by
    induction k with
    | zero => simp [checkpoints]
    | succ k ih =>
      dsimp only at ih ⊢
      rw [checkpoints]
      split
      · rename_i ok
        refine ⟨Nat.le_refl _,?_,by omega⟩
        intro i hi
        by_cases eq : i = k
        · exact eq.symm ▸ ok.2
        exact ih.2.1 i (by omega)
      rename_i no
      refine ⟨by omega,ih.2.1,fun _ pass => ?_⟩
      by_cases early : checkpoints a (q*64) k < k
      · exact ih.2.2 early pass
      have same : checkpoints a (q*64) k = k := by omega
      exact no ⟨same,same ▸ pass⟩
  obtain ⟨size,past,fail⟩ := run (pairs q)
  exact ⟨by rw [Dual.count big]; exact size,past,by rw [Dual.count big]; exact fail⟩

theorem bound (b : Nat) {q : Nat} (x : Fresh.Data) (big : 512 ≤ q) :
    cutAt b q x ≤ pairs q := by
  have := (checked b x big).within
  rwa [Dual.count big] at this

def widths (b w : Nat → Nat) (x : Fresh.Stream) (i : Nat) := bill z (b i) (w i) (x i)
def uses (b w : Nat → Nat) (x : Fresh.Stream) (i : Nat) :=
  consumed (w i) (cutAt (b i) (w i) (x i))
def scores (b w : Nat → Nat) (x : Fresh.Stream) (i : Nat) :=
  sheet z (w i) (cutAt (b i) (w i) (x i))
def ordinal (w : Nat → Nat) (i : Nat) := slot (w i)

abbrev Runs := Dual.Executes (validator z)

variable {s : Sluice} {b r w : Nat → Nat} {x : Fresh.Stream} {n d : Nat}

theorem admitted (proof : mismatch.Closed) (size : Dual.Large b w n)
    {tr : Fresh.Traces} (run : Runs z b w x n tr) (i : Nat) (hi : i < n) :
    z.motor.Admitted supply (widths z b w x i) (Dual.lower b w tr i) (scores z b w x i)
      (uses b w x i) := by
  obtain ⟨e,t,⟨ok,ptr,len⟩,vals,ran⟩ := run i hi
  have big := (size i hi).1
  obtain ⟨k,stop,path⟩ := (machine z proof).2 ok ran (by omega)
  rw [ptr,len,vals] at stop
  rw [Dual.lower,path,ptr,len,stop.unique (checked _ _ big)]
  exact admit z _ big (bound _ _ big)

def launch (v : Pacer z.gear s) (r w : Nat → Nat) (k : Pool.Key) :=
  v.clock.atTick (z.motor.fill (v.clock.count ∘ r) w k).start

/-- The ledger names real addresses. The duration includes every
    instruction in the actual path and all outstanding fills. -/
structure Scheduled (v : Pacer z.gear s) (r b w : Nat → Nat) (x : Fresh.Stream)
    (n d : Nat) : Prop where
  correct : Implements (validator z) (Slice.function answer)
  runs : ∃ tr, Runs z b w x n tr
  fits : ∃ clocks plans, Quarters .front (scores z b w x) clocks plans n d 150 5 ∧
    ∀ tr, Runs z b w x n tr →
      s.Salvo supply r (widths z b w x) (uses b w x) (ordinal w)
        (Fresh.lower b tr) n d plans
        (fun k => launch z v r (widths z b w x) (k.1,ordinal w k.1 k.2))

theorem schedule (proof : mismatch.Closed) (v : Pacer z.gear s) (size : Dual.Large b w n)
    (x : Fresh.Stream) (r : Nat → Nat) :
    Scheduled z v r b w x n (v.horizon z.drain r (widths z b w x) n) := by
  have ok := (machine z proof).1
  obtain ⟨tr,ran⟩ := size.inhabited ok x
  let a := v.clock.count ∘ r
  let h := widths z b w x
  have permit := admitted z proof size ran
  have seats := z.motor.quarters a h (score:=scores z b w x) (age:=15) (consumed:=uses b w x)
    permit (fun _ _ => retired z _ _) (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)
  rw [← v.booked (drain:=z.drain) z.room 24]
  refine ⟨ok,⟨tr,ran⟩,_,_,seats.stall v.clock,?_⟩
  intro actual real
  have dock := z.motor.assemble a h (score:=scores z b w x) (consumed:=uses b w x)
    (admitted z proof size real) (fun _ _ => rfl)
  have simple : ∀ i, i < n → Cadence.Immediate (z.motor.placement a h i (scores z b w x i)) := by
    intro i hi job mem
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    exact (permit i hi).core.instant j hj
  have frame := v.retime (drain:=z.drain) z.room 24 (r:=r) simple (fun _ _ => rfl) dock
  apply Sluice.scatter (size:=w) (rank:=ordinal w) (tape:=Fresh.lower b actual)
    (start:=launch z v r h) frame (fun i hi => Dual.wiring (size i hi).1)
  intro i hi
  have big := (size i hi).1
  have lt := bound (b i) (x i) big
  refine ⟨?_,(Brake.size z big lt).2.2.2⟩
  change consumed (w i) (cutAt (b i) (w i) (x i)) ≤ charge z (w i) (cutAt (b i) (w i) (x i))
  rw [consumed]; split
  · omega
  rw [show cutAt (b i) (w i) (x i) = pairs (w i) by omega,full z big]
  exact Nat.le_refl _

end Accelerando.Utf8.Brake
