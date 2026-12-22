import Accelerando.Models.V3.Crucible
import Accelerando.Bounds.Inventory
import Accelerando.Schedule.Shadow

namespace Accelerando.V3.Kiln
open Conveyor Joint

/-- Keep the price of observing input apart from that of producing a
    new payload. A plain load does not automatically get billed twice. -/
structure Price extends Tariff where
  read : Nat

def Price.burn (p : Price) := p.read + p.peak

def nominal : Price := ⟨⟨2,2,1,by decide,by decide⟩,1⟩

variable {K : Type} (p : Price)

def read (s : Stamped K) := s.op.reads
def made (s : Stamped K) := (if s.op.form = .vector then 1 else 0) + s.extra

def charge (s : Stamped K) :=
  read s*p.read + made s*p.mint + s.writes*p.transfer + s.single*p.single

def bill (z : List (Stamped K)) := z.flatMap fun s => [0,charge p s]

theorem balance (z : List (Stamped K)) :
    (bill p z).sum = demand read z*p.read + demand made z*p.mint +
      demand Stamped.writes z*p.transfer + demand Stamped.single z*p.single := by
  induction z with
  | nil => simp [bill,demand]
  | cons s z ih =>
    change (0 :: charge p s :: bill p z).sum = _
    rw [List.sum_cons,List.sum_cons,ih,charge]
    simp only [demand,List.map_cons,List.sum_cons,Nat.add_mul]
    omega

/-- If observations force n reads and 2n output sectors are rich,
    the read cut and the payload cut can be collected simultaneously. -/
theorem cost {n : Nat} {z : List (Stamped K)} (reads : n ≤ demand read z)
    (cut : Inventory.Cut (2*n) (demand Stamped.writes z) (demand made z)) :
    n*p.burn + demand Stamped.single z*p.single ≤ (bill p z).sum := by
  have w := cut.price p.transfer p.mint
  rw [Nat.min_eq_right p.favor,Nat.add_comm p.transfer,
    Nat.mul_comm 2, Nat.mul_assoc] at w
  rw [balance,Price.burn,Nat.mul_add,Nat.add_assoc (demand read z*p.read) (demand made z*p.mint),
    Nat.add_comm (_ * p.mint)]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ reads) w) _

/-- For an all-paired trace, the tariff is a nonnegative combination of
    ordinary resource draws. Data is separate on a general-register store. -/
def prices : Shadow Port :=
  [(.read,p.read),(.vector,p.mint),(.write,p.transfer-p.mint),(.data,p.mint)]

def plain (z : List (Op K)) := z.map fun op => (⟨op,true,0⟩ : Stamped K)

theorem unstamp (z : List (Op K)) : (plain z).map Stamped.op = z := by
  simp [plain,Function.comp_def]

theorem shadow (z : List (Op K)) :
    (z.map Op.expand).flatMap (Shadow.menu (prices p)) = bill p (plain z) := by
  have each (op : Op K) :
      Shadow.menu (prices p) op.expand = [0,charge p ⟨op,true,0⟩] := by
    obtain ⟨form,s,t⟩ := op
    have := p.favor
    cases form <;>
      simp [Op.expand,Shadow.menu,Shadow.price,Shadow.quote,load,demand,prices,
        charge,made,read,Op.reads,Stamped.single,Stamped.writes,Op.writes,front,issue,route] <;>
      omega
  simp [plain,bill,List.flatMap_map,each]

theorem size [DecidableEq K] (z : List (Op K)) :
    ((clock K).lower z).length = (bill p (plain z)).length := by
  have h := Conveyor.size p.toTariff (plain z)
  rw [tickets,unstamp] at h
  rw [h]
  simp [fees,bill,List.length_flatMap]

end Accelerando.V3.Kiln
