import Accelerando.Results.Bitset.Surface
import Accelerando.Models.V3.Queue

namespace Accelerando.Bitset.Spatial
open Joint

def queue (p : Phase) := V3.Queue.clock (color p)

def reaches (p : Phase) (k : Kernel) (d : Nat) :=
  Arbiter.meets (machine .ports p) (V3.Queue.source (color p)) (track k) d

theorem small_blocks : ∀ k : Kernel, V3.Queue.visible (track k) := by
  intro k
  cases k <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem issued : ∀ a b : Fin 8, reaches (a,b) .scalar 7 := by
  repeat refine Fin.forall_fin_succ.mpr ⟨by decide +kernel, ?_⟩
  exact fun i => Fin.elim0 i

/-- With empty scoreboard and no input advice, simple oldest-ready
    arbitration reaches the lower bound against clairvoyant schedules. -/
theorem causal (p : Phase) :
    Clock.Duel (machine .ports p).clock (queue p) (slice p) (admits p)
      (routine Kernel.scalar.bytes) 7 := by
  apply Clock.Duel.enter (earliest p .ports)
    (Arbiter.refinement (machine .ports p) (V3.Queue.source (color p)))
  rintro tr ⟨_,_,pre,ran⟩
  rw [(correct .scalar p).only pre ran]
  exact (Arbiter.meets_iff (machine .ports p) (V3.Queue.source (color p)) (track .scalar) 7).mp
    (issued p.1 p.2)

theorem online (p : Phase) :
    (queue p).Optimal (slice p) (admits p) (routine Kernel.scalar.bytes) 7 :=
  (causal p).rules

end Accelerando.Bitset.Spatial
