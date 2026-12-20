import Accelerando.Schedule.Warp
import Accelerando.Schedule.Order

namespace Accelerando.Joint.Scoreboard

variable {K R : Type} {h : Nat} {z : Tile K R}

/-- A wall-clock retirement time. Wait for the h-th opening after
    dispatch; all completions remain in actual wall ticks. -/
def exits (c : Cadence) (h : Nat) (b : Beat K R) := c.atTick (b.enter+h)

def live (c : Cadence) (h t : Nat) (z : Tile K R) :=
  demand (fun b => if c.atTick b.enter ≤ t ∧ t < exits c h b then 1 else 0) z

def flush (c : Cadence) (h t : Nat) (z : Tile K R) :=
  demand (fun b => if exits c h b = t then 1 else 0) z

structure Reclaims (c : Cadence) (h width : Nat) (z : Tile K R) : Prop where
  ordered : z.Pairwise (fun a b => exits c h a ≤ exits c h b)
  clears : ∀ b ∈ z, (c.warp b.front).finish ≤ exits c h b ∧
    (c.warp b.back).finish ≤ exits c h b
  retires : ∀ t, flush c h t z ≤ width
  bounded : ∀ t, live c h t z ≤ h*width

theorem Dwell.reclaim [DecidableEq R] {cap : Supply R}
    (ok : Dwell h z) (c : Cadence) (unit : R) (width : Nat) (stamp : Stamped unit z)
    (parent : z.Pairwise (fun a b => a.enter ≤ b.enter))
    (rate : ∀ t, cap unit t ≤ width) (pool : Fits cap (footprint .single (plan z))) :
    Reclaims c h width z := by
  have issued := queue unit width stamp rate pool h
  constructor
  · exact parent.imp fun ab => c.order.mpr (Nat.add_le_add_right ab _)
  · intro b m
    exact ⟨c.reserve (ok b m).1,c.reserve (ok b m).2⟩
  · intro t
    refine Nat.le_trans ?_ (issued (c.count t)).1
    apply demand_mono
    intro b _
    unfold exits
    simp only [c.atLive]
    split <;> split <;> omega
  intro t
  refine Nat.le_trans ?_ (issued (c.count (t+1)-1)).2
  apply demand_mono
  intro b _
  have before : c.atTick b.enter ≤ t ↔ b.enter < c.count (t+1) := by
    rw [c.before];omega
  have later : t < exits c h b ↔ c.count (t+1) ≤ b.enter+h := c.released.symm
  simp only [before,later]
  split <;> split <;> omega

end Accelerando.Joint.Scoreboard
