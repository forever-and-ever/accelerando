import Accelerando.Results.Bitset.Online

namespace Accelerando.Bitset.Spatial.Exchange
open AArch64.Block Joint V3.Packets

/-- Exchange the two loads from X2, leaving every other word unchanged. -/
def code :=
  let words := Kernel.scalar.bytes
  words.take 4 ++ (words.drop 12).take 4 ++ (words.drop 8).take 4 ++
    (words.drop 4).take 4 ++ words.drop 16

def rows := (compile 32 code).getD []
def swapped := annotate code (Tape.path rows)
def whereAt : Phase := (0,1)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

private theorem decoded : compile 32 code = some rows ∧ Tape.check role rows ∧
    ∀ j ∈ cells, Tape.symbolic role rows j = some (Kernel.scalar.expected j) := by
  decide +kernel

theorem correct : Uniform (routine code) (slice whereAt) swapped := by
  have same (s : Entry) : Kernel.execute rows s = finish s (difference (input s)) := by
    unfold Kernel.execute
    congr 1
    funext j
    exact Tape.sound (a := alphabet) (x := input s) (Kernel.old s) 0 eval
      (decoded.2.2 j (List.mem_finRange _))
  suffices Uniform (Kernel.routine code) contract (Tape.path rows) from
    (this.annotate (annotate code)).restrict _
  apply Uniform.graph
  intro s _
  refine ⟨Kernel.execute rows s,⟨rows,decoded.1,rfl,rfl⟩,?_,?_⟩
  · rw [same]; exact ⟨rfl,rfl⟩
  rintro _ _ ⟨body,h,rfl,rfl⟩
  rw [decoded.1,Option.some.injEq] at h
  subst body
  exact ⟨rfl,rfl⟩

/-- Same arithmetic and registers. A joint optimizer hides the bank
    conflict; the causal arbiter exposes it as a one-tick loss. -/
theorem separation :
    (machine .ports whereAt).clock.meets swapped 7 ∧
    (queue whereAt).meets swapped 8 ∧
    ¬ (queue whereAt).meets swapped 7 := by
  let free := mark swapped (· / 10)
    [(0,0),(1,0),(0,0),(1,0),(5,0),(5,0),(5,0),(5,0),(6,0),(6,0),(1,0)]
  refine ⟨⟨assign ((machine .ports whereAt).lower swapped) free,?_⟩,?_,?_⟩
  · unfold free; decide +kernel
  · exact (Arbiter.meets_iff (machine .ports whereAt) (V3.Queue.source (color whereAt))
      swapped 8).mp (by decide +kernel)
  rw [queue,V3.Queue.clock,← Arbiter.meets_iff]
  decide +kernel

end Accelerando.Bitset.Spatial.Exchange
