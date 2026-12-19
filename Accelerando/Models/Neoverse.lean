import Accelerando.Models.AArch64
import Accelerando.Models.NeoverseV3.HotV1
import Accelerando.Models.Overlap
import Accelerando.Models.Recent

namespace Accelerando.Neoverse

structure Core where
  scale : Nat
  positive : 0 < scale := by decide

def v3 : Core := ⟨5, by decide⟩
def v2 : Core := ⟨4, by decide⟩

def traffic (c : Core) : Shared Op where
  first := Op.reads
  second := Op.writes
  a := 5
  b := 5
  rate := 3 * c.scale
  positive := Nat.mul_pos (by decide) c.positive

def resources (c : Core) : List (Resource Op) := [
  (traffic c).row,
  { units op := 4 * max 1 (op.reads + op.writes)
    rate := 5 * c.scale, positive := Nat.mul_pos (by decide) c.positive },
  { units op := 5 * ((op.pipe == .vector).toNat + if op.isVector then 2 * op.writes else 0)
    rate := 4 * c.scale, positive := Nat.mul_pos (by decide) c.positive },
  { units op := (op.pipe == .branch).toNat, rate := 3 }]

structure Forecast where
  cycles : Nat
  span : Nat
  depth : Nat
  hits : Nat
  service : Nat

def forecast (c : Core) (t : AArch64.Trace) : Forecast :=
  let p := NeoverseV3.HotV1.profile
  let s := p.measure t.ops
  let depth := p.timing.depth t.ops
  let hits := Recent.count 4 t.stores
  let stores := pressure (3 * (demand Op.writes t.ops + hits)) 4
  let service := Resource.bottleneck (resources c) t.ops stores
  let cycles := max (max s.span s.packet.groups) (overlap 2 3 service depth)
  ⟨cycles, s.span, depth, hits, service⟩

def price (c : Core) (t : AArch64.Trace) := (forecast c t).cycles

theorem trafficFloor (c : Core) {t : AArch64.Trace} {r w : Nat}
    (reads : r ≤ demand Op.reads t.ops) (writes : w ≤ demand Op.writes t.ops) :
    (traffic c).floor r w ≤ price c t := by
  apply (traffic c).bound (trace := t.ops) _ reads writes
  exact Nat.le_trans (Resource.dominates (List.mem_cons_self ..) t.ops _)
    (Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))

end Accelerando.Neoverse
