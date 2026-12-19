import Accelerando.Results.Raid5.Bounds
import Accelerando.Models.Shared

namespace Accelerando.Raid5

variable {E : Type} {r w : E → Nat} {width : Nat} {tr : List E}

/-- The same hard execution must pay both terms. No per-input
    unconditional store bound is assumed. -/
def Traffic (width : Nat) (r w : E → Nat) (tr : List E) :=
  Accounted (fun m : Memory => m) answer width r tr ∧
    Written (fun _ => 255) (answer (fun _ => 0)) width w tr

theorem traffic_iff :
    Traffic width r w tr ↔
      16384 ≤ width * demand r tr ∧ 4096 ≤ width * demand w tr := by
  refine and_congr accounted_iff ⟨?_, ?_⟩
  · intro frame
    rw [← List.length_finRange (n := 4096)]
    exact frame.work (List.nodup_finRange _) (fun i _ => by simp [answer, rebuild])
  · intro enough
    refine ⟨List.finRange 4096, ?_, by simpa using enough⟩
    intro k miss
    exact False.elim (miss (List.mem_finRange k))

end Accelerando.Raid5
