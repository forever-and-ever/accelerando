import Accelerando.Results.Utf8.Dual.Basin
import Accelerando.Schedule.Feedback

namespace Accelerando.Utf8.Dual
open Joint Zen2.Weir
open Fresh (Layout ready uniform)

def gear : Gear := ⟨8,40,by decide,by decide⟩

def motor := gear.motor (drain:=52) (by decide) 24

def drive := Clutch.drive (motor.marshal sheet slot)

variable {s : Sluice} {p : Pool} {b r w : Nat → Nat} {q n d : Nat}

abbrev Adaptive (v : Pacer gear s) (r b w : Nat → Nat) :=
  Scheduled s (drive v.clock.live)
    (fun i => v.clock.nest (motor.time (v.clock.count ∘ r) w i (sheet (w i)))) r b w

/-- One and the same driver on every machine and credit sequence. -/
theorem interlock (proof : mismatch.Closed) (v : Pacer gear s)
    (size : Large b w n) (sorted : ∀ i j, i ≤ j → r i ≤ r j) :
    Adaptive v r b w n (v.horizon 52 r w n) := by
  have ok := (machine proof).1
  obtain ⟨tr,taken⟩ := size.inhabited ok (fun _ _ => 0)
  let wall := v.clock
  let a := wall.count ∘ r
  have ordered : ∀ i j, i ≤ j → a i ≤ a j :=
    fun i j le => wall.monotone (sorted i j le)
  have admitted := admitTrace proof motor.scale (by decide) size taken.actual
  have seats := motor.quarters a w (score:=fun i => sheet (w i)) (age:=15)
    admitted (fun i _ => retired (pairs (w i))) (fun _ => Nat.le_refl _)
    (fun _ _ => Nat.le_refl _)
  rw [← v.booked (drain:=52) (by decide) 24]
  refine ⟨ok,size.inhabited ok,_,_,Clutch.follows wall (motor.follows sheet a w n ordered slot),
    seats.stall wall,?_⟩
  intro events run
  refine v.couple (drain:=52) (by decide) 24 (slot:=slot) (r:=r)
    (plan:=fun i => motor.placement a w i (sheet (w i)))
    (fun i hi => wiring (size i hi).1) ?_ (fun _ _ => rfl)
    (motor.assemble a w (score:=fun i => sheet (w i))
      (admitTrace proof motor.scale (by decide) size run) (fun _ _ => rfl))
  intro i hi job mem
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  exact (admitted i hi).core.instant j hj

theorem simultaneous (proof : mismatch.Closed) (v : Pacer gear s)
    (size : Large b w n) {delay advance : Nat} (phase : v.Phase p delay advance) :
    ∃ t, Adaptive v ready b w n t ∧
      t*p.channels ≤ (demand w (List.range n)+52)*p.latency + delay :=
  ⟨_,interlock proof v size (fun _ _ _ => Nat.le_refl _),phase.burst 52 w n⟩

theorem adaptiveBound (proof : mismatch.Closed) (v : Pacer gear s)
    (size : Large b w n) (sorted : ∀ i j, i ≤ j → r i ≤ r j)
    {delay advance : Nat} (phase : v.Phase p delay advance) :
    ∃ t, Adaptive v r b w n t ∧
      t*p.channels ≤ p.frontier r w n + 104*p.latency + delay + advance :=
  ⟨_,interlock proof v size sorted,phase.regret 52 r w n⟩

end Accelerando.Utf8.Dual
