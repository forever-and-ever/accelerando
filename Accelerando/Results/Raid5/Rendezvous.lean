import Accelerando.Bounds.Attainment
import Accelerando.Models.Rendezvous
import Accelerando.Results.Raid5.Locality

namespace Accelerando.Raid5.Arm.Wide.Join
open AArch64 Neoverse

def Realizes (code : List Nat) (t : Schedule) :=
  Local.Realizes code t.toFootprint ∧
    ∃ p, program code = some p ∧ t.narrow = demand short p.path

def trace : Schedule := ⟨Local.trace, demand short body.path⟩

theorem realizes : Realizes image trace :=
  ⟨Local.realizes, body, decoded, rfl⟩

def Eligible (t : Schedule) := Local.Eligible t.toFootprint

theorem certify (c : Core)
    (hit : Rendezvous.price c trace = (Locality.service c).floor 1024 256) :
    Optimal Realizes Eligible (Rendezvous.price c) image ((Locality.service c).floor 1024 256) := by
  refine (Locality.service c).optimal (ops := fun t : Schedule => t.ops)
    ?_ (fun t => Locality.covers c t.toFootprint _) realizes Wide.admitted hit
  intro u ok
  obtain ⟨a, b⟩ := traffic_iff.mp ok
  change 1024 ≤ demand Op.reads u.ops ∧ 256 ≤ demand Op.writes u.ops
  omega

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

theorem costV3 : Rendezvous.price v3 trace = 436 := by decide +kernel
theorem costV2 : Rendezvous.price v2 trace = 544 := by decide +kernel

theorem optimalV3 : Optimal Realizes Eligible (Rendezvous.price v3) image 436 := certify v3 costV3
theorem optimalV2 : Optimal Realizes Eligible (Rendezvous.price v2) image 544 := certify v2 costV2

end Accelerando.Raid5.Arm.Wide.Join
