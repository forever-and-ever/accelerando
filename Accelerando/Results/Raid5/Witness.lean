import Accelerando.ISA.X86.Execution
import Accelerando.Specs.Raid5

namespace Accelerando.Raid5
open X86

def image : List Nat := [
  0x31, 0xc0,
  0xc5, 0xfd, 0x6f, 0x04, 0x06,
  0xc5, 0xfd, 0xef, 0x04, 0x02,
  0xc5, 0xfd, 0xef, 0x04, 0x01,
  0xc4, 0xc1, 0x7d, 0xef, 0x04, 0x00,
  0xc5, 0xfd, 0x7f, 0x07,
  0xc5, 0xfd, 0x6f, 0x4c, 0x06, 0x20,
  0xc5, 0xf5, 0xef, 0x4c, 0x02, 0x20,
  0xc5, 0xf5, 0xef, 0x4c, 0x01, 0x20,
  0xc4, 0xc1, 0x75, 0xef, 0x4c, 0x00, 0x20,
  0xc5, 0xfd, 0x7f, 0x4f, 0x20,
  0x48, 0x83, 0xc7, 0x40,
  0x48, 0x83, 0xc0, 0x40,
  0x48, 0x3d, 0x00, 0x10, 0x00, 0x00,
  0x75, 0xb9]

def line : List Encoded := [
  ⟨.load 0 0 0,5⟩, ⟨.mix 0 0 1 0,5⟩, ⟨.mix 0 0 2 0,5⟩,
  ⟨.mix 0 0 3 0,6⟩, ⟨.store 0 0,4⟩,
  ⟨.load 1 0 32,6⟩, ⟨.mix 1 1 1 32,6⟩, ⟨.mix 1 1 2 32,6⟩,
  ⟨.mix 1 1 3 32,7⟩, ⟨.store 1 32,5⟩,
  ⟨.advance true 64,4⟩, ⟨.advance false 64,4⟩, ⟨.cmp 4096,6⟩, ⟨.jne 71,2⟩]

def init : Encoded := ⟨.clear,2⟩

def execution := init :: (List.replicate 64 line).flatten

theorem decoded : decode image = some (init::line) := by decide +kernel

def Prefix (x : Raid5.Memory) (s : State) (n : Nat) :=
  s.ax = n ∧ s.di = n ∧ ∀ j < n, s.out j = rebuild x j

private theorem lineSafe {x : Raid5.Memory} {s : State} {n : Nat}
    (pre : Prefix x s n) (align : n % 64 = 0) (space : n + 64 ≤ 4096) : safe x s line := by
  obtain ⟨a, d, _⟩ := pre
  simp [line, safe, legal, advance, X86.replace, a, d]
  omega

private theorem lineStep {x : Raid5.Memory} {s : State} {n : Nat} (pre : Prefix x s n) :
    Prefix x (run x s line) (n+64) ∧ ((run x s line).zero = true ↔ n+64 = 4096) := by
  obtain ⟨a, d, old⟩ := pre
  simp [Prefix, run, line, advance, X86.replace, X86.write, X86.source, a, d]
  intro j hj
  split
  · have h : n + 32 + (j - (n+32)) = j := by omega
    simp [h, rebuild]
  · split
    · have h : n + (j - n) = j := by omega
      simp [h, rebuild]
    · exact old j (by omega)

theorem allLines (x : Raid5.Memory) (s : State) (n k : Nat) (pos : k > 0)
    (eq : n + 64*k = 4096) (pre : Prefix x s n) :
    ∃ t, Loop x line s k t ∧ Prefix x t 4096 := by
  let inv := fun k s => ∃ n, n + 64*k = 4096 ∧ Prefix x s n
  have step : ∀ k s, inv (k+1) s →
      safe x s line ∧ inv k (run x s line) ∧ ((run x s line).zero = true ↔ k = 0) := by
    rintro k s ⟨n, last, prefixOk⟩
    obtain ⟨next, z⟩ := lineStep prefixOk
    exact ⟨lineSafe prefixOk (by omega) (by omega), ⟨n+64, by omega, next⟩, z.trans (by omega)⟩
  obtain ⟨t, ran, m, last, out⟩ := ISA.Loop.countdown (done := State.zero)
    (safe := fun s => safe x s line) (step := fun s => run x s line)
    inv step pos (s := s) ⟨n, eq, pre⟩
  exact ⟨t, ran, (show m = 4096 by omega) ▸ out⟩

theorem correct (x : Raid5.Memory) (s : State) (entry : s.di = 0) :
    ∃ t, Executes image x s t execution ∧ ∀ i < 4096, t.out i = rebuild x i := by
  have pre : Prefix x (advance x s init) 0 := by simp [Prefix, advance, init, entry]
  obtain ⟨t, ran, _, _, out⟩ := allLines _ _ 0 64 (by decide) (by decide) pre
  exact ⟨t, ⟨init, line, 64, decoded, rfl, by simp [backEdge, line], trivial, ran, rfl⟩, out⟩

end Accelerando.Raid5
