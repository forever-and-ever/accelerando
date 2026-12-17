import Accelerando.Bounds.Adaptive
import Accelerando.Models.NeoverseV3.HotV1
import Accelerando.Models.NeoverseV3.Lower
import Accelerando.Results.Raid5.Arm
import Accelerando.Results.Raid5.Bounds

namespace Accelerando.Raid5.Arm
open AArch64 NeoverseV3

def trace := loop.path.map service

def Realizes (code : List Nat) (ops : List Op) : Prop :=
  ∃ path, ops = path.map service ∧
    ∀ x s, entry s → ∃ t, Executes code x s t path ∧
      (∀ i < 4096, t.out i = rebuild x i) ∧
      ∀ u path', Executes code x s u path' → path = path' ∧ t = u

theorem realizes : Realizes image trace := by
  refine ⟨loop.path, rfl, ?_⟩
  intro x s start
  obtain ⟨t, ran, output⟩ := correct x s start
  exact ⟨t, ran, output, fun _ _ other => ran.unique other⟩

def Eligible := Accounted (fun m : Raid5.Memory => m) answer 16 Op.reads

theorem adaptive {S : Type} (step : S → Adaptive.Action S Nat Octet Page Op 16) :
    Refines (Adaptive.Solves (fun m : Raid5.Memory => m) answer Op.reads step)
      (Adaptive.Runs (fun m : Raid5.Memory => m) Op.reads step) Eligible :=
  Adaptive.refines

def HardWrite := Written (fun _ => 255) (answer (fun _ => 0)) 16 Op.writes

theorem outputV1 (tr : List Op) (ok : HardWrite tr) : 128 ≤ HotV1.price tr :=
  writeFloor HotV1.writeLaw (by decide) ok

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

theorem costV1 : HotV1.price trace = 342 := by decide +kernel

theorem optimalV1 : Optimal Realizes Eligible HotV1.price image 342 :=
  certifyReads (width := 16) realizes HotV1.readLaw (by decide) (by decide +kernel) costV1

end Accelerando.Raid5.Arm
