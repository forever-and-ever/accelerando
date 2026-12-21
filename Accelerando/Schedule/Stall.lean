import Accelerando.Schedule.Quarters

namespace Accelerando.Joint

def Cadence.nest (c u : Cadence) : Cadence where
  atTick t := c.atTick (u.atTick t)
  step t := Nat.lt_of_not_ge fun h => Nat.not_le_of_lt (u.step t) (c.order.mp h)

variable {G R : Type} {width h b : Nat} {unit : R}

namespace Scoreboard
variable {z : Tile G R} (c u : Cadence)

theorem stallFlush (t : Nat) :
    flush (c.nest u) h t z ≤ flush u h (c.count t) z := by
  apply demand_mono
  intro x _
  have live : exits (c.nest u) h x = t → exits u h x = c.count t :=
    fun e => (c.atLive.mp e).2
  split <;> split <;> omega

theorem stallLive (t : Nat) :
    live (c.nest u) h t z ≤ live u h (c.count (t+1)-1) z := by
  apply demand_mono
  intro x _
  have early : (c.nest u).atTick x.enter ≤ t ↔ u.atTick x.enter < c.count (t+1) := by
    rw [c.before]; exact Nat.lt_succ_iff.symm
  have late : t < exits (c.nest u) h x ↔ c.count (t+1) ≤ exits u h x := c.released.symm
  simp only [early,late]
  split <;> split <;> omega

variable {u}

private theorem exitsIn {x : Beat G R} {s : Slot R}
    (ok : (u.warp s).finish ≤ exits u h x) :
    ((c.nest u).warp s).finish ≤ exits (c.nest u) h x :=
  c.reserve (i:=u.atTick s.start) (k:=s.route.duration) ok

theorem Reclaims.stall (ok : Reclaims u h width z) : Reclaims (c.nest u) h width z :=
  ⟨ok.ordered.imp (fun h => c.order.mpr h),
   fun x hx => ⟨exitsIn c (ok.clears x hx).1,exitsIn c (ok.clears x hx).2⟩,
   fun t => Nat.le_trans (stallFlush c u t) (ok.retires _),
   fun t => Nat.le_trans (stallLive c u t) (ok.bounded _)⟩

theorem Retires.stall [DecidableEq R] (ok : Retires u unit h b width z) :
    Retires (c.nest u) unit h b width z :=
  ⟨ok.closed,fun x hx => ⟨exitsIn c (ok.clears x hx).1,exitsIn c (ok.clears x hx).2⟩,
    ok.ordered.imp (fun h => c.order.mpr h),ok.capacity.stall c⟩

end Scoreboard

open Scoreboard
variable [DecidableEq R] {cap : Supply R} {r w : Nat → Nat} {d n entries : Nat}

theorem Quarters.stall {score : Nat → Score G R} {clock : Nat → Cadence} {plan : Nat → Plan R}
    (ok : Quarters unit score clock plan n d entries width) (c : Cadence) :
    Quarters unit score (c.nest ∘ clock) (fun i => (plan i).map c.warp)
      n (c.atTick d) entries width := by
  refine ⟨?_,fun i hi => (ok.trial i hi).stall c,
    fun i hi => c.order.mpr (ok.ends i hi),?_,?_⟩
  · intro i hi
    rw [ok.same i hi,List.map_map]
    rfl
  · intro t
    refine Nat.le_trans (demand_mono ?_) (ok.frees (c.count t))
    exact fun _ _ => stallFlush c _ _
  intro t
  refine Nat.le_trans (demand_mono ?_) (ok.occupied (c.count (t+1)-1))
  exact fun _ _ => stallLive c _ _

end Accelerando.Joint
