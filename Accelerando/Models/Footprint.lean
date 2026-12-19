import Accelerando.Models.Contention
import Accelerando.Models.Neoverse

namespace Accelerando.AArch64

abbrev Sector := Nat × Nat

structure Footprint extends Trace where
  loads : List Sector

def inputs (s : State) : Insn → List Sector
  | .load _ _ b off => [(b, (s.offset b + off) / 16)]
  | .loadPair _ _ b off =>
    let k := (s.offset b + off) / 16
    [(b,k), (b,k+1)]
  | _ => []

def readKeys : State → List Insn → List Sector
  | _, [] => []
  | s, i::is => inputs s i ++ readKeys (advance (fun _ => 0) s i) is

def footprint (path : List Insn) : Option Footprint := do
  return ⟨← lower path, readKeys zero path⟩

theorem readKeys_length (s : State) (path : List Insn) :
    (readKeys s path).length = demand Op.reads (path.map service16) := by
  induction path generalizing s with
  | nil => simp [readKeys, demand]
  | cons i is ih =>
    rw [readKeys, List.length_append, ih]
    cases i <;> simp [inputs, demand, service16, NeoverseV3.service]

end Accelerando.AArch64

namespace Accelerando.Neoverse
open AArch64 NeoverseV3.HotV1

theorem previous (c : Core) (t : Trace) : Neoverse.price c t =
    profile.blend 2 3 (resources c) t.ops
      (pressure (3 * (demand Op.writes t.ops + Recent.count 4 t.stores)) 4) := rfl

namespace Locality

def service (c : Core) : Shared Op where
  first := Op.reads
  second := Op.writes
  a := 3
  b := 5
  rate := 2 * c.scale
  positive := Nat.mul_pos (by decide) c.positive

def common (c : Core) := (resources c).tail

theorem split (c : Core) : resources c = (traffic c).row :: common c := rfl

def rows (c : Core) := (service c).row :: common c

def conflict (a b : Sector) :=
  a.1 == b.1 && a.2 != b.2 && a.2 % 32 == b.2 % 32

def aliases (t : Footprint) := Recent.conflicts 4 conflict t.loads

def vectors (t : Footprint) := demand (fun op => op.isVector.toNat) t.ops

def rewrite (t : Footprint) :=
  let hit := fun n => Recent.count n t.stores
  let extra := (hit 4 - hit 1) + (hit 6 - hit 1)
  pressure (8 * demand Op.writes t.ops + 3 * extra) 10

def issue (c : Core) (t : Footprint) :=
  pressure (15 * vectors t + c.scale * aliases t) (12 * c.scale)

def price (c : Core) (t : Footprint) :=
  profile.blend 3 5 (rows c) t.ops (max (rewrite t) (issue c t))

theorem trafficFloor (c : Core) {t : Footprint} {r w : Nat}
    (reads : r ≤ demand Op.reads t.ops) (writes : w ≤ demand Op.writes t.ops) :
    (service c).floor r w ≤ price c t :=
  (service c).bound (profile.blend_covers 3 5 (List.mem_cons_self ..) t.ops _) reads writes

end Locality
end Accelerando.Neoverse
