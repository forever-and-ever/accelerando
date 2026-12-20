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
  rintro _ _ ⟨_,⟨rows,eq,rfl,rfl⟩,rfl⟩
  rw [k.compiled,Option.some.injEq] at eq
  subst rows
  have checked := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp k.verified_all).1).2
  let init := (trial p).extract ((trial p).start full)
  have paid := charged k
  refine ⟨paid.1,_,Tape.accounts (a := alphabet) checked init 0 eval full,?_,rfl,?_⟩
  · constructor
    · intro key _
      apply paid.2
      obtain ⟨b,j⟩ := key
      cases b <;> simp [tag,tags] <;> omega
    intro j _
    apply paid.2
    simp [tag,tags]
    omega
  intro y _
  refine ⟨Kernel.execute k.script (sample p y),track k,⟨_,⟨_,k.compiled,rfl,rfl⟩,rfl⟩,?_⟩
  change extract (Kernel.execute k.script (sample p y)) = Tape.execute alphabet k.script 0 eval y init
  unfold Kernel.execute
  rw [sample_keys,k.writeback,k.writeback]
  funext j
  exact patched 65536 (difference y) (sample p y).data j

end Accelerando.Bitset.Spatial
