import Accelerando.Results.Widen.Calendar

namespace Accelerando.Widen.Calendar

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem enter (p : Fin 2) : start p.val := by
  revert p
  rw [Fin.forall_fin_two]
  constructor <;> decide +kernel

theorem steady (p : Fin 2) : run p.val := by
  revert p
  rw [Fin.forall_fin_two]
  constructor <;> decide +kernel

theorem leave (p : Fin 2) (r : Fin 8) : finish p.val r.val := by
  revert p r
  rw [Fin.forall_fin_two]
  constructor <;> decide +kernel

end Accelerando.Widen.Calendar
