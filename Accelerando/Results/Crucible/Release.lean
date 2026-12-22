import Accelerando.Schedule.Clear
import Accelerando.Results.Crucible.Pressure

namespace Accelerando.Crucible
open Joint V3.Conveyor Rhythm
open Joint.Scoreboard

variable {a : Nat} {r : Request}

theorem dispatch : Scoreboard.Stamped .decode (r.script a) := by
  intro b hb
  have mem := List.mem_map_of_mem (f:=Beat.op) hb
  change b.op ∈ path (beats a r.g r.t) at mem
  rw [(Rhythm.checked r.fit a).path,sheet] at mem
  obtain ⟨⟨f,s,t⟩,_,eq⟩ := List.mem_map.mp mem
  simp only [← eq,Op.expand]
  cases f <;> decide +kernel

private theorem silent (i t : Nat) (le : (i+1)/1 ≤ t) :
    load (footprint .single (rail i)) .decode t = 0 := by
  have ne : i ≠ t := by omega
  simp [rail,link,Widen.Calendar.control,footprint,Slot.draws,Workload.phase,load,demand,ne]

variable (c : Cadence) (rs : List Request)

def clocked := c.cursor line Request.tick rs

def schedule := (clocked c rs).flatMap fun q => q.2.script q.1

theorem inOrder : (schedule c rs).Pairwise (fun a b => a.enter ≤ b.enter) := by
  refine (Service.sequence (X:=Request) (w:=1) (charge:=line.cost) (atTime:=c.count ∘ Request.tick)
    (fun a r => r.script a) Beat.enter ?_ ?_ 0 rs).1
  · intro a r
    exact (Rhythm.checked r.fit a).order.retirement 0
  intro a r b m
  have early := valid.starts r a b.front (List.mem_flatMap.mpr ⟨_,m,List.mem_cons_self⟩)
  exact ⟨early,admission dispatch (honored r a)
    (emptyAfter (row:=rail) (width:=1) Port.decode silent) b m⟩

theorem dispatched : c.dispatch line Request.tick rs = (plan (schedule c rs)).map c.warp := by
  unfold Cadence.dispatch Cadence.placeAt
  rw [← List.map_flatMap]
  simp only [schedule,plan,List.flatMap_assoc]
  rfl

theorem occupancy : Reclaims c 11 10 (schedule c rs) := by
  have age : Dwell 11 (schedule c rs) := by
    intro b mem
    obtain ⟨q,_,m⟩ := List.mem_flatMap.mp mem
    exact (Rhythm.checked q.2.fit _).dwell b m
  have stamped : Scoreboard.Stamped .decode (schedule c rs) := by
    intro b mem
    obtain ⟨q,_,m⟩ := List.mem_flatMap.mp mem
    exact dispatch b m
  have pool := (valid.complete (c.count ∘ Request.tick) rs).pooled
  have eq : plan (schedule c rs) = (clocked c rs).flatMap line.atSlot := by
    simp only [schedule,plan,List.flatMap_assoc]
    rfl
  exact age.reclaim c .decode 10 stamped (inOrder c rs)
    (cap:=reserve) (fun _ => Nat.le_refl _) (by rw [eq]; exact pool)

end Accelerando.Crucible
