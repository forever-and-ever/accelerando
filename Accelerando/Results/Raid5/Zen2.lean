import Accelerando.Bounds.Adaptive
import Accelerando.Results.Raid5.Bounds
import Accelerando.Models.Zen2.HotV1
import Accelerando.Models.Zen2.Pipeline
import Accelerando.Models.Zen2.Lower
import Accelerando.Results.Raid5.Witness

namespace Accelerando.Raid5
open Zen2

def trace := execution.map service

/-- A single dynamic trace for all inputs, from the checked decoder and loop. -/
def Realizes (code : List Nat) (ops : List Op) : Prop :=
  ∃ path, ops = path.map service ∧
    ∀ x s, s.di = 0 → ∃ t, X86.Executes code x s t path ∧
      (∀ i < 4096, t.out i = rebuild x i) ∧
      ∀ u path', X86.Executes code x s u path' → path = path' ∧ t = u

def Eligible := Accounted (fun m : Memory => m) answer 32 Op.reads

theorem realizes : Realizes image trace := by
  refine ⟨execution, rfl, ?_⟩
  intro x s entry
  obtain ⟨t, ran, output⟩ := correct x s entry
  exact ⟨t, ran, output, fun _ _ other => ran.unique other⟩

theorem Realizes.unique {code : List Nat} {t u : List Op}
    (a : Realizes code t) (b : Realizes code u) : t = u := by
  let s : X86.State := ⟨0, 0, fun _ => 0, fun _ _ => 0, false⟩
  obtain ⟨_, rfl, left⟩ := a
  obtain ⟨_, rfl, right⟩ := b
  obtain ⟨_, h, _⟩ := left (fun _ => 0) s rfl
  obtain ⟨_, g, _⟩ := right (fun _ => 0) s rfl
  rw [(h.unique g).1]

theorem eligible : Eligible trace := by
  refine ⟨fun _ => 0, List.range 16384, ?_, ?_⟩
  · intro y same
    funext i
    have atByte (k : Nat) (h : k < 16384) : 0 = y k := same k (List.mem_range.mpr h)
    unfold answer rebuild
    rw [← atByte i.val (by omega), ← atByte (4096 + i.val) (by omega),
        ← atByte (8192 + i.val) (by omega), ← atByte (12288 + i.val) (by omega)]
  · rw [List.length_range]
    decide +kernel

theorem adaptive {State : Type}
    (step : State → Adaptive.Action State Nat Octet Page Op 32) :
    Refines (Adaptive.Solves (fun m : Memory => m) answer Op.reads step)
      (Adaptive.Runs (fun m : Memory => m) Op.reads step) Eligible :=
  Adaptive.refines

def HardWrite := Written (fun _ => 255) (answer (fun _ => 0)) 32 Op.writes

theorem outputV1 (tr : List Op) (ok : HardWrite tr) : 128 ≤ HotV1.price tr :=
  writeFloor HotV1.writeLaw (by decide) ok

theorem outputV2 (tr : List Op) (ok : HardWrite tr) : 128 ≤ HotV2.price tr :=
  writeFloor HotV2.writeLaw (by decide) ok

theorem outputV3 (tr : List Op) (ok : HardWrite tr) : 128 ≤ HotV3.price tr :=
  writeFloor HotV3.writeLaw (by decide) ok

theorem outputV4 (tr : List Op) (ok : HardWrite tr) : 128 ≤ HotV4.price tr :=
  writeFloor HotV4.writeLaw (by decide) ok

theorem certify {price : List Op → Nat} {rate : Nat} (law : Capacity Op.reads price rate)
    (paid : price trace = pressure 16384 (32 * rate)) (pos : 0 < 32 * rate := by decide) :
    Optimal Realizes Eligible price image (pressure 16384 (32 * rate)) := by
  refine ⟨⟨trace, realizes, eligible, paid⟩, ?_⟩
  intro ops covered
  exact readFloor law pos covered

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem costV1 : HotV1.price trace = 256 := by decide +kernel
theorem costV2 : HotV2.price trace = 256 := by decide +kernel

theorem optimalV1 : Optimal Realizes Eligible HotV1.price image 256 :=
  certify HotV1.readLaw costV1

theorem optimalV2 : Optimal Realizes Eligible HotV2.price image 256 :=
  certify HotV2.readLaw costV2

theorem noRmw : trace.any HotV3.rmw = false := by decide +kernel

/-- Transfer rather than re-evaluate the new clock in the kernel. -/
theorem optimalV3 : Optimal Realizes Eligible HotV3.price image 256 := by
  apply optimalV2.addConstraint (fun ops => (HotV3.weighted 2 ops).cycles)
  intro ops h _
  rw [h.unique realizes, HotV3.preserves noRmw]
  exact Nat.le_of_eq costV2

theorem optimalV4 : Optimal Realizes Eligible HotV4.price image 256 := by
  apply optimalV3.addConstraint (fun ops => HotV4.cycles (HotV4.measure ops))
  intro ops h _
  rw [h.unique realizes]
  decide +kernel

theorem portable : Optimal Realizes Eligible Pipeline.fourth image 256 := by
  rw [funext Pipeline.hotV4]
  exact optimalV4

end Accelerando.Raid5
