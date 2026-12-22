import Accelerando.Results.Sieve.Calendar

namespace Accelerando.Sieve.Calendar

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem doors (p : Fin 3) : entrance p.val := by revert p; decide +kernel
theorem steady (p : Fin 3) : spacious p.val := by revert p; decide +kernel
theorem burst (p : Fin 3) : compressed p.val := by revert p; decide +kernel
theorem exits (p : Fin 3) (r : Fin 12) : finish p.val r.val := by revert p r; decide +kernel

end Accelerando.Sieve.Calendar
