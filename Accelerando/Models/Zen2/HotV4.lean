import Accelerando.Models.Zen2.HotV3

namespace Accelerando.Zen2.HotV4

/-- Reuse of an RMW result is distinct from retirement of its load. -/
def step (lag : Nat) (c : HotV2.Clock) (op : Op) : HotV2.Clock :=
  let d := HotV3.step 2 c op
  if HotV3.rmw op then
    let available := HotV2.completion c op d.release + lag
    {d with ready := stamp c.ready op available}
  else d

def measure (ops : List Op) (lag : Nat := 1) := ops.foldl (step lag) {}

def cycles (c : HotV2.Clock) : Nat :=
  let loops := c.branches.countP (fun entry => entry.2 > 1)
  max c.pressure c.span + 21 * max c.exits (loops - 1)

def price (ops : List Op) := max (HotV3.price ops) (cycles (measure ops))

theorem readLaw : Capacity Op.reads price 2 := by
  intro ops
  exact Nat.le_trans (HotV3.readLaw ops) (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))

theorem writeLaw : Capacity Op.writes price 1 := by
  intro ops
  exact Nat.le_trans (HotV3.writeLaw ops) (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))

end Accelerando.Zen2.HotV4
