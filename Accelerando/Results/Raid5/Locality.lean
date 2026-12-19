import Accelerando.Results.Raid5.Neoverse
import Accelerando.Models.Footprint

namespace Accelerando.Raid5.Arm.Wide.Local
open AArch64 Neoverse

def Realizes (code : List Nat) (t : Footprint) :=
  Wide.Realizes code t.toTrace ∧
    ∃ p, program code = some p ∧ t.loads = readKeys zero p.path

def trace : Footprint := ⟨Wide.trace, readKeys zero body.path⟩

theorem realizes : Realizes image trace :=
  ⟨Wide.realizes, body, decoded, rfl⟩

def Eligible (t : Footprint) := Wide.Eligible t.toTrace

theorem floor (c : Core) {t : Footprint} (h : Eligible t) :
    (Locality.service c).floor 1024 256 ≤ Locality.price c t := by
  obtain ⟨a, b⟩ := traffic_iff.mp h
  exact Locality.trafficFloor c (by omega) (by omega)

theorem certify (c : Core) (attained : Locality.price c trace = (Locality.service c).floor 1024 256) :
    Optimal Realizes Eligible (Locality.price c) image ((Locality.service c).floor 1024 256) :=
  ⟨⟨trace, realizes, Wide.admitted, attained⟩, fun _ h => floor c h⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

theorem costV3 : Locality.price v3 trace = 436 := by decide +kernel
theorem costV2 : Locality.price v2 trace = 544 := by decide +kernel

theorem optimalV3 : Optimal Realizes Eligible (Locality.price v3) image 436 := certify v3 costV3
theorem optimalV2 : Optimal Realizes Eligible (Locality.price v2) image 544 := certify v2 costV2

end Accelerando.Raid5.Arm.Wide.Local
