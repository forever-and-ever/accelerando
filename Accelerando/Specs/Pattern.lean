import Accelerando.Core.ByteBank

namespace Accelerando.Pattern
open ByteBank

/-- The pattern is a pair of sixteen-byte vectors. -/
def repeatAt (v : Nat → Memory) (i : Nat) := v (i%32/16) (i%16)

def paint (v : Nat → Memory) (old : Memory) (p n : Nat) := write old p (32*n) (repeatAt v)

theorem zero (v : Nat → Memory) (old : Memory) (p : Nat) : paint v old p 0 = old := by
  funext j
  simp [paint,write];omega

theorem tile (v : Nat → Memory) (old : Memory) (p n : Nat) :
    paint v (write (write old p 16 (v 0)) (p+16) 16 (v 1)) (p+32) n = paint v old p (n+1) := by
  funext j
  by_cases h : p+32 ≤ j ∧ j < p+32 + 32*n
  · have step : j - p = 32 + (j - (p+32)) := by omega
    rw [paint,write,if_pos h,paint,write,if_pos (by omega),step,repeatAt,repeatAt]
    simp [Nat.add_mod]
  rw [paint,write,if_neg h,paint,write,write,write]
  unfold repeatAt
  repeat' split
  all_goals first | rfl | omega | (congr 1 <;> omega)

end Accelerando.Pattern
