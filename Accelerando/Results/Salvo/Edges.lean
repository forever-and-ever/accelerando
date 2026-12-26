import Accelerando.Results.Salvo.Replay

namespace Accelerando.Salvo

set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem live (swap : Bool) (o : Order) : arrives swap o := by
  cases swap <;> cases o <;> decide +kernel

end Accelerando.Salvo
