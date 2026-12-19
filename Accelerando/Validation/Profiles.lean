import Accelerando.Models.Tariff
import Accelerando.Models.Rendezvous
import Accelerando.Models.Zen2.Pipeline

namespace Accelerando

open Tariff

namespace Zen2.Pipeline

def tariff := ((pipeline (profile 0 0)).peak (pipeline (profile 2 0))).peak
  (pipeline (profile 2 1 (some 1)))

theorem tariff_price (ops : List Op) : tariff.price ops = HotV4.price ops := by
  change max (max ((pipeline _).price ops) ((pipeline _).price ops))
    ((pipeline _).price ops) = _
  rw [pipeline_price, pipeline_price, pipeline_price]
  exact hotV4 ops

end Zen2.Pipeline

namespace Neoverse.Rendezvous
open AArch64

private def rewrite : Tariff Schedule :=
  let delayed := fun n => count fun t : Schedule =>
    Recent.count n t.stores - Recent.count 1 t.stores
  let writes := count fun t : Schedule => demand Op.writes t.ops
  ((writes.scale 8).add (((delayed 4).add (delayed 6)).scale 3)).atRate 10

private def vector (c : Core) : Tariff Schedule :=
  let work := count fun t : Schedule => 5 * Locality.vectors t.toFootprint - t.narrow
  let conflict := count fun t : Schedule => Locality.aliases t.toFootprint
  let issue := ((work.scale 3).add (conflict.scale c.scale)).atRate (12 * c.scale)
  issue.add (count debt)

def tariff (c : Core) : Tariff Schedule :=
  blend NeoverseV3.HotV1.profile 3 5 (·.ops) (Locality.rows c) (rewrite.peak (vector c))

theorem tariff_price (c : Core) (t : Schedule) :
    (tariff c).price t = price c t := by
  rw [tariff, blend_price]
  rfl

/-- Only the rate card changes between these cores. -/
theorem shared_inputs (a b : Core) (t : Schedule) :
    (tariff a).read t = (tariff b).read t := rfl

end Neoverse.Rendezvous
end Accelerando
