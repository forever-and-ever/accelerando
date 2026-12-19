import Accelerando.ISA.X86.Vector
import Accelerando.Specs.Prefix

namespace Accelerando.Json
open ISA.Lanes X86.Block

def table := splat 8 (move 8 0x00003d0003000000)
def bias := splat 1 (move 4 31)
def flags (v : Vector) :=
  let delta := saturate v bias
  equal (shuffle table delta) delta

/-- Subtraction collapses controls to 0. Quote and backslash become
    3 and 61. The shuffle must not introduce aliases at any other byte. -/
private def probe (b : Byte) :=
  let delta := BitVec.ofNat 8 (b.toNat - 31)
  let selected := if delta.toNat < 128 then
    move 8 0x00003d0003000000 (delta.toNat % 8) else 0
  ((if selected = delta then 255 else 0) : Byte).getLsbD 7

set_option maxHeartbeats 2000000 in
private theorem classify : ∀ b : Byte, probe b = Scan.escape b := by decide +kernel

theorem lane (v : Vector) (j : Nat) : (flags v j).getLsbD 7 = Scan.escape (v j) := by
  have atBias : (bias j).toNat = 31 := by unfold bias splat; rw [Nat.mod_one]; rfl
  have index (k : Nat) : (j/16 * 16 + k%16) % 8 = k%8 := by omega
  rw [← classify]
  simp only [flags,equal,shuffle,table,splat,saturate,atBias,index]
  rfl

theorem locate (m : Scan.Memory) (a : Nat) {n : Nat} (fits : n ≤ 32) :
    firstSet (signs (flags (readBytes m a n))) = Scan.first Scan.escape a n m := by
  rw [← (Scan.least Scan.escape a n m).padded fits (pad := 0) rfl]
  unfold signs Scan.first
  rw [first_packed]
  apply congrArg (fun p => (List.finRange 32).findIdx p)
  funext i
  rw [lane]
  simp [readBytes]

end Accelerando.Json
