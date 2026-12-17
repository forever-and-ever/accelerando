import Accelerando.ISA.AArch64.Execution
import Accelerando.Specs.Raid5

namespace Accelerando.Raid5.Arm
open AArch64

def image : List Nat := [
  0x05, 0x08, 0x80, 0xd2,  0x20, 0x04, 0x40, 0xad,  0x42, 0x0c, 0x40, 0xad,
  0x64, 0x14, 0x40, 0xad,  0x86, 0x1c, 0x40, 0xad,  0x00, 0x1c, 0x22, 0x6e,
  0x21, 0x1c, 0x23, 0x6e,  0x00, 0x1c, 0x24, 0x6e,  0x21, 0x1c, 0x25, 0x6e,
  0x00, 0x1c, 0x26, 0x6e,  0x21, 0x1c, 0x27, 0x6e,  0x00, 0x04, 0x00, 0xad,
  0x20, 0x04, 0x41, 0xad,  0x42, 0x0c, 0x41, 0xad,  0x64, 0x14, 0x41, 0xad,
  0x86, 0x1c, 0x41, 0xad,  0x00, 0x1c, 0x22, 0x6e,  0x21, 0x1c, 0x23, 0x6e,
  0x00, 0x1c, 0x24, 0x6e,  0x21, 0x1c, 0x25, 0x6e,  0x00, 0x1c, 0x26, 0x6e,
  0x21, 0x1c, 0x27, 0x6e,  0x00, 0x04, 0x01, 0xad,  0x00, 0x00, 0x01, 0x91,
  0x21, 0x00, 0x01, 0x91,  0x42, 0x00, 0x01, 0x91,  0x63, 0x00, 0x01, 0x91,
  0x84, 0x00, 0x01, 0x91,  0xa5, 0x04, 0x00, 0xf1,  0x81, 0xfc, 0xff, 0x54]

def pair (off : Nat) : List Insn := [
  .loadPair 0 1 1 off, .loadPair 2 3 2 off, .loadPair 4 5 3 off, .loadPair 6 7 4 off,
  .mix 16 0 0 2, .mix 16 1 1 3, .mix 16 0 0 4, .mix 16 1 1 5,
  .mix 16 0 0 6, .mix 16 1 1 7, .storePair 0 1 0 off]

def line := pair 0 ++ pair 32 ++ [
  .add 0 64, .add 1 64, .add 2 64, .add 3 64, .add 4 64, .dec, .bne 28]

def loop : Program := ⟨64, line⟩

theorem decoded : program image = some loop := by decide +kernel

def Prefix (x : Raid5.Memory) (k : Nat) (s : State) :=
  s.left = k ∧ ∃ n, n + 64*k = 4096 ∧
    (∀ r ≤ 4, s.offset r = n) ∧ ∀ j < n, s.out j = rebuild x j

set_option maxHeartbeats 1200000 in
private theorem progress (x : Raid5.Memory) (k : Nat) (s : State)
    (pre : Prefix x (k+1) s) :
    safe x s line ∧ Prefix x k (run x line s) ∧ (done (run x line s) = true ↔ k = 0) := by
  obtain ⟨left, n, eq, ptr, old⟩ := pre
  have a := ptr 0 (by decide)
  have b := ptr 1 (by decide)
  have c := ptr 2 (by decide)
  have d := ptr 3 (by decide)
  have e := ptr 4 (by decide)
  constructor
  · simp [line, pair, safe, legal, allowed, access, advance, AArch64.replace, left, a, b, c, d, e]
    omega
  refine ⟨⟨?_, n+64, by omega, ?_, ?_⟩, ?_⟩
  · simp [line, pair, run, advance, AArch64.replace, left]
  · intro r hr
    simp [line, pair, run, advance, AArch64.replace, ptr r hr]
    repeat' first | omega | split
  · intro j hj
    simp [line, pair, run, advance, AArch64.replace, AArch64.write, lane, source, a, b, c, d, e]
    split
    · rw [show n + 32 + 16 + (j - (n + 32 + 16)) = j by omega]
      rfl
    · split
      · rw [show n + 32 + (j - (n + 32)) = j by omega]
        rfl
      · split
        · rw [show n + 16 + (j - (n + 16)) = j by omega]
          rfl
        · split
          · rw [show n + (j - n) = j by omega]
            rfl
          · exact old j (by omega)
  · simp [line, pair, done, run, advance, AArch64.replace, left]

theorem correct (x : Raid5.Memory) (s : State) (start : entry s) :
    ∃ t, Executes image x s t loop.path ∧ ∀ i < 4096, t.out i = rebuild x i := by
  have pre : Prefix x 64 (advance x s (.init 64)) :=
    ⟨rfl, 0, rfl, start, fun _ h => by omega⟩
  obtain ⟨t, ran, _, n, eq, _, output⟩ := ISA.Loop.countdown
    (safe := fun u => safe x u line) (step := run x line) (done := done)
    (Prefix x) (progress x) (by decide) pre
  exact ⟨t, ⟨loop, decoded, by simp [loop, legal], ran, rfl⟩, fun i h => output i (by omega)⟩

end Accelerando.Raid5.Arm
