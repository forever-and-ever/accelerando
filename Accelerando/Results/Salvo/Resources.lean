import Accelerando.Results.Salvo.Replay
import Accelerando.Models.V3.Counter

namespace Accelerando.Salvo
open Joint

def count (swap : Bool) (o : Order) :=
  Radix.test (clock swap).supply V3.position 4096
    (footprint (.periodic o.target.ticks) ((deliveries swap o).flatMap Delivery.absolute))

set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

private theorem receipts (swap : Bool) (o : Order) : count swap o := by
  cases swap <;> cases o <;> decide +kernel

theorem capacity (swap : Bool) (o : Order) : fits swap o := Radix.checked (receipts swap o)

end Accelerando.Salvo
