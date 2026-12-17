import Accelerando.Models.Zen2.HotV2

namespace Accelerando.Zen2.HotV3

def rmw (op : Op) := op.reads > 0 && op.writes > 0

/-- Additional load-history entries affect later releases only. -/
def step (extra : Nat) (c : HotV2.Clock) (op : Op) : HotV2.Clock :=
  let d := HotV2.step c op
  if rmw op then
    {d with loadQueue := Nat.repeat (fun w => w.push d.span) extra d.loadQueue}
  else d

def weighted (extra : Nat) (ops : List Op) := ops.foldl (step extra) {}

def price (ops : List Op) := max (HotV2.price ops) (weighted 2 ops).cycles

theorem preserves {ops : List Op} (clean : ops.any rmw = false) (extra : Nat) :
    weighted extra ops = HotV2.measure ops := by
  suffices same : ∀ c, ops.foldl (step extra) c = ops.foldl HotV2.step c from same {}
  induction ops with
  | nil => exact fun _ => rfl
  | cons op tail ih =>
    simp at clean
    intro c
    rw [List.foldl_cons, List.foldl_cons, ih (by simpa using clean.2)]
    simp only [step, clean.1, Bool.false_eq_true, ↓reduceIte]

theorem readLaw : Capacity Op.reads price 2 := by
  intro ops
  exact Nat.le_trans (HotV2.readLaw ops) (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))

theorem writeLaw : Capacity Op.writes price 1 := by
  intro ops
  exact Nat.le_trans (HotV2.writeLaw ops) (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))

end Accelerando.Zen2.HotV3
