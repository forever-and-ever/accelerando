import Accelerando.Results.Crucible.Separation
import Accelerando.Schedule.Dragnet

namespace Accelerando.Crucible
open Joint Cadence
variable {m a d : Nat}

theorem pairedColours :
    refill.pulses.Monitored m a d ↔ 0 < m ∧ (d ≤ a ∨ 9 ≤ m ∧ 8*d ≤ 9*a) :=
  (quantized (r:=16) (T:=18) (by decide) (by decide)).cliff 8 (by decide)

theorem splitColours :
    paced.pulses.Monitored m a d ↔ 0 < m ∧ (d ≤ a ∨ 5 ≤ m ∧ 4*d ≤ 5*a) :=
  (quantized (r:=16) (T:=20) (by decide) (by decide)).cliff 4 (by decide)

end Accelerando.Crucible
