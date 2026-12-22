import Accelerando.Results.Prep.Calendar
import Accelerando.Schedule.Runway

namespace Accelerando.Prep.Pipeline
open Joint Joint.Scoreboard V3.Conveyor AArch64.Stencil

def events := switches 2 32
def ops := stream events

def press : Runway Reg Port :=
  ⟨supply,rail,ops.map Op.expand,256,10,9,fun a => rhythm.play a true events⟩

theorem qualifies : press.Valid := by
  refine ⟨funded,fun a => ⟨seam,?_⟩⟩
  exact pipeline a (events:=events) (by decide)

theorem bounded (xs : List Nat) :
    let z := press.timeline xs
    Dwell 10 z ∧ z.Pairwise (fun b c => b.enter + 10 ≤ c.enter + 10) ∧
    ∀ t, retire 10 t z ≤ 10 ∧ active 10 t z ≤ 100 := by
  apply qualifies.retirement .decode 10 (fun _ => Nat.le_refl _)
  · intro op mem
    obtain ⟨⟨f,s,t⟩,_,rfl⟩ := List.mem_map.mp mem
    simp only [Op.expand]
    cases f <;> decide +kernel
  · intro i t later
    have ne : i ≠ t := by omega
    change load (footprint .single (rail i)) Port.decode t = 0
    simp [rail,slot,footprint,Slot.draws,Workload.phase,load,demand,ne]

abbrev line := press.stage

theorem attained (xs : List Nat) :
    Batch supply (fun _ => (clock Reg).lower ops) line.atSlot
      (line.bookings id xs) (line.target id xs + 9) :=
  qualifies.book.complete id xs

theorem causal {xs : List Nat} (ordered : Service.Ordered id xs) :
    (line.controller id).follows (Service.Stage.ready id) xs (line.runs id xs) :=
  qualifies.book.follows ordered

theorem volume : demand Op.writes ops = 512 := by
  have count (bs : List Bool) :
      demand Op.writes (bs.flatMap row) = bs.length*8 := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.flatMap_cons,demand_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
      cases b <;> rfl
  rw [ops,stream,demand_append,demand_append,count,events,switches_length _ _ (by decide)]
  rfl

theorem optimal : Slope press.Runs (press.Rival .write 512) 256 1 9 0 := by
  refine qualifies.saturates (r:=Port.write) (rate:=2) (by decide)
    (fun _ => Nat.le_refl _) (V3.Conveyor.clear ops) ?_
  intro p legal
  exact Nat.le_trans (Nat.le_of_eq volume.symm) (written ops legal)

end Accelerando.Prep.Pipeline
