import Accelerando.Results.Salvo.Replay

namespace Accelerando.Salvo

set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem live : ∀ swap o, arrives swap o := by decide +kernel

end Accelerando.Salvo
