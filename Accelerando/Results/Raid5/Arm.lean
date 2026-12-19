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

/-- Unroll by any number of 32-byte chunks. The decoder, not this
    construction, checks the encodings and the actual branch target. -/
def chunks : Nat → List Insn
  | 0 => []
  | u+1 => chunks u ++ pair (32*u)

def finish (u : Nat) : List Insn := [
  .add 0 (32*u), .add 1 (32*u), .add 2 (32*u), .add 3 (32*u),
  .add 4 (32*u), .dec, .bne (11*u + 6)]

def unroll (u count : Nat) : Program := ⟨count, chunks u ++ finish u⟩

private def Block (x : Raid5.Memory) (k n limit : Nat) (s : State) :=
  s.left = k ∧ (∀ r ≤ 4, s.offset r = n) ∧ ∀ j < limit, s.out j = rebuild x j

private theorem block (x : Raid5.Memory) (k n u : Nat) (s : State)
    (align : n % 32 = 0) (room : n + 32*u ≤ 4096) (pre : Block x k n n s) :
    safe x s (chunks u) ∧ Block x k n (n + 32*u) (run x (chunks u) s) := by
  induction u with
  | zero => simpa [chunks, run, safe] using pre
  | succ u ih =>
    obtain ⟨earlier, state⟩ := ih (by omega)
    rw [chunks, safe_append, run_append]
    refine ⟨⟨earlier, ?_⟩, ?_⟩
    · generalize run x (chunks u) s = t at *
      obtain ⟨_, ptr, _⟩ := state
      simp [pair, safe, legal, access, allowed, advance, AArch64.replace, ptr]
      omega
    · generalize run x (chunks u) s = t at *
      obtain ⟨left, ptr, old⟩ := state
      refine ⟨?_, ?_, ?_⟩
      · simp [pair, run, advance, AArch64.replace, left]
      · simpa only [pair, run, List.foldl_cons, List.foldl_nil, advance,
          AArch64.replace] using ptr
      intro j hj
      simp [pair, run, advance, AArch64.replace, AArch64.write, lane, source, ptr]
      split
      · rw [show n + 32*u + 16 + (j - (n + 32*u + 16)) = j by omega]
        rfl
      · split
        · rw [show n + 32*u + (j - (n + 32*u)) = j by omega]
          rfl
        · exact old j (by omega)

private def Prefix (x : Raid5.Memory) (u k : Nat) (s : State) :=
  ∃ n, n % 32 = 0 ∧ n + 32*u*k = 4096 ∧ Block x k n n s

private theorem progress (x : Raid5.Memory) (u k : Nat) (s : State)
    (pre : Prefix x u (k+1) s) :
    safe x s (chunks u ++ finish u) ∧
    Prefix x u k (run x (chunks u ++ finish u) s) ∧
    (done (run x (chunks u ++ finish u) s) = true ↔ k = 0) := by
  obtain ⟨n, align, eq, start⟩ := pre
  rw [Nat.mul_succ] at eq
  obtain ⟨valid, state⟩ := block x (k+1) n u s align (by omega) start
  rw [safe_append, run_append]
  generalize run x (chunks u) s = t at *
  obtain ⟨left, ptr, output⟩ := state
  refine ⟨⟨valid, ?_⟩, ⟨n+32*u, by omega, by omega, ?_, ?_, output⟩, ?_⟩
  · simp [finish, safe, legal, advance, left, ptr]
    omega
  · simp [finish, run, advance, left]
  · intro r hr
    simp [finish, run, advance, ptr r hr]
    repeat' first | omega | split
  · simp [finish, done, run, advance, left]

theorem correctUnroll {code : List Nat} {u count : Nat}
    (decodes : program code = some (unroll u count))
    (extent : 32*u*count = 4096) (valid : 0 < count ∧ count < 65536)
    (x : Raid5.Memory) (s : State) (start : entry s) :
    ∃ t, Executes code x s t (unroll u count).path ∧ ∀ i < 4096, t.out i = rebuild x i := by
  have pre : Prefix x u count (advance x s (.init count)) :=
    ⟨0, rfl, by omega, rfl, start, fun _ h => by omega⟩
  obtain ⟨t, ran, n, _, eq, _, _, output⟩ := ISA.Loop.countdown
    (safe := fun z => safe x z (chunks u ++ finish u))
    (step := run x (chunks u ++ finish u)) (done := done)
    (Prefix x u) (progress x u) valid.1 pre
  simp only [Nat.mul_zero] at eq
  exact ⟨t, ⟨unroll u count, decodes, valid, ran, rfl⟩, fun i h => output i (by omega)⟩

theorem correct (x : Raid5.Memory) (s : State) (start : entry s) :
    ∃ t, Executes image x s t loop.path ∧ ∀ i < 4096, t.out i = rebuild x i :=
  correctUnroll (u := 2) (count := 64) decoded rfl (by decide) x s start

end Accelerando.Raid5.Arm
