import Accelerando.Schedule.Headway
import Accelerando.Results.Utf8.Brake.Exposure

namespace Accelerando.Utf8.Brake
open Joint Stencil

variable {b q : Nat} {x : Fresh.Data}

theorem clear (big : 512 ≤ q) (yes : answer (b*64) (q*64) x = 1) :
    cutAt b q x = Dual.pairs q := by
  have valid : Valid (block (q*64) (offset b x)) := by
    unfold answer at yes
    split at yes
    · assumption
    contradiction
  have stop := checked b x big
  apply Nat.le_antisymm (bound b x big)
  apply Nat.le_of_not_gt
  intro lt
  rw [← Dual.count big] at lt
  exact stop.failed lt (passes valid (by omega) lt)

namespace Offline

theorem inversion {s : Sluice} (a z : Pitch) (order : a.lead ≤ z.lead)
    (big : 512 ≤ q) (yes : answer (b*64) (q*64) x = 1) :
    cost z s b q x * (q+13) ≤ cost a s b q x * (q+z.drain) := by
  have reach : a.gear.reach ≤ z.gear.reach := by
    change a.reach ≤ z.reach
    unfold Pitch.reach; omega
  have h := Pacer.headway (h:=z.gear) (Pacer.eager a.gear s) (Nat.le_refl _) reach (q+z.drain) (q+13)
  rw [show q+13+a.gear.reach-1 = q+a.drain by change q+13+a.reach-1 = q+(a.reach+12); omega] at h
  unfold cost time bill
  rw [clear big yes,full z big,full a big]
  exact h

end Offline
end Accelerando.Utf8.Brake
