import Accelerando.Results.Bitset.Image
import Accelerando.Results.Bitset.Placement
import Accelerando.Models.V3.Memory

namespace Accelerando.Bitset.Spatial
open Joint V3.Packets AArch64.Block

def routine (bytes : List Nat) := (Kernel.routine bytes).annotate (annotate bytes)
def track (k : Kernel) := annotate k.bytes k.trace

theorem correct (k : Kernel) (p : Phase) :
    Uniform (routine k.bytes) (slice p) (track k) :=
  (k.correct.annotate (annotate k.bytes)).restrict _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem charged (k : Kernel) :
    formed (track k) ∧ ∀ t ∈ tags, t ∈ Packet.labels (bookings (track k)) := by
  cases k <;> decide +kernel

theorem admitted (k : Kernel) (p : Phase) : admits p (routine k.bytes) := by
  apply V3.Slice.admitted k.solves
  refine ⟨(charged k).1,?_⟩
  intro r hr i hi
  apply (charged k).2
  have covers : ∀ b ∈ [0,1,2], ∀ j ∈ List.range 2, (b,j) ∈ tags := by decide
  exact covers _ hr _ hi

end Accelerando.Bitset.Spatial
