import Accelerando.Results.Salvo.Orders
import Accelerando.Results.Salvo.Exclusion

namespace Accelerando.Salvo
open Joint

def jobs (swap : Bool) := (clock swap).lower track

def deliveries (swap : Bool) (o : Order) : List (Delivery V3.Unit) :=
  (schedule swap o).map fun (t,row) => ⟨t,assign (jobs swap) (expand row)⟩

def arrives (swap : Bool) (o : Order) :=
  ∀ r ∈ deliveries swap o, placed .single (jobs swap) r.plan ∧ Done r.plan o.target.latency

def fits (swap : Bool) (o : Order) :=
  Fits (clock swap).supply (footprint (.periodic o.target.ticks)
    ((deliveries swap o).flatMap Delivery.absolute))

instance {swap : Bool} {o : Order} : Decidable (arrives swap o) := by
  unfold arrives
  infer_instance

instance {swap : Bool} {o : Order} : Decidable (fits swap o) := by
  unfold fits
  infer_instance

def Achieved (swap : Bool) (o : Order) :=
  ∃ rs, rs.length = o.target.calls ∧
    Pace (clock swap).supply (jobs swap) o.target.ticks o.target.latency rs

theorem placed (swap : Bool) (o : Order) (solo : arrives swap o) (together : fits swap o) :
    Achieved swap o := by
  have length : (deliveries swap o).length = o.target.calls := by
    cases swap <;> cases o <;> rfl
  refine ⟨_,length,Pace.of_pool ?_ ?_ (fun _ _ => rfl) solo together⟩
  · cases o <;> decide
  rw [length]; cases o <;> decide

end Accelerando.Salvo
