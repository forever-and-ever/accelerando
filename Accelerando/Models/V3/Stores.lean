import Accelerando.Models.V3.Conveyor

namespace Accelerando.V3.Conveyor
open Joint

variable {K : Type}

def Op.writes (op : Op K) :=
  match op.form with
  | .store | .spill => 1
  | _ => 0

theorem written [DecidableEq K] (tr : List (Op K)) {p : Plan Port} {w : Workload}
    {cap : Supply Port} (ok : Legal cap w ((clock K).lower tr) p) :
    demand Op.writes tr ≤ demand (meter .write) p := by
  refine Nat.le_trans ?_ (Scoreboard.debit (code := tr.map Op.expand) ok .write)
  have exactFee (op : Op K) : Scoreboard.fee .write op.expand = op.writes := by
    rcases op with ⟨f,_,_⟩
    cases f <;> rfl
  simp [demand,Function.comp_def,exactFee]

theorem clear [DecidableEq K] (tr : List (Op K)) :
    ∀ j ∈ (clock K).lower tr, Trails .write 0 j := by
  apply Scoreboard.trail
  intro op mem
  obtain ⟨⟨f,s,t⟩,_,rfl⟩ := List.mem_map.mp mem
  simp only [Op.expand]
  cases f <;> decide +kernel

end Accelerando.V3.Conveyor
