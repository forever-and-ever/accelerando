import Accelerando.Bounds.Census

namespace Accelerando.Puncture
open Census

abbrev Board (n c : Nat) (V : Type) := Fin c → Fin n → V
abbrev Holes (n c : Nat) := Fin c → Fin n

variable {n c a b : Nat} {V A Y : Type}

/-- Locations can depend on the board, and need not line up. -/
def Outside (holes : Holes n c) (x y : Board n c V) :=
  ∀ j i, i ≠ holes j → x j i = y j i

def Recovers (result : Board n c V → Y) :=
  ∀ h x y, Outside h x y → result x = result y → x = y

/-- Drop the last row, moving its public digit into the hole. -/
def redact (h : Holes n c) (x : Board n c V) : Board (n-1) c V :=
  fun j i =>
    let k := if i.val = (h j).val then n-1 else i.val
    x j ⟨k,by dsimp [k]; split <;> omega⟩

theorem public_eq {h : Holes n c} {x y : Board n c V}
    (eq : redact h x = redact h y) : Outside h x y := by
  intro j i ne
  have lt : (h j).val < n := (h j).isLt
  by_cases last : i.val = n-1
  · have j' : (h j).val < n-1 := by omega
    have same := congrFun (congrFun eq j) ⟨_,j'⟩
    simpa [redact,← last] using same
  have j' : i.val < n-1 := by omega
  have same := congrFun (congrFun eq j) ⟨_,j'⟩
  simpa [redact,show i.val ≠ (h j).val by omega] using same

/-- If every input can hide a row per column, the holes and
    side message together must carry at least one row of information. -/
theorem bound (alphabet : Code V b) (channel : Code A a)
    {result : Board n c V → Y} (recovers : Recovers result)
    (pos : 0 < n) (base : 0 < b)
    (notice : Board n c V → A)
    (hide : ∀ x, ∃ h, ∀ y, notice x = notice y → Outside h x y → result x = result y) :
    b^c ≤ a * n^c := by
  let holes := fun x => Classical.choose (hide x)
  let send := fun x => (notice x,holes x,redact (holes x) x)
  let store := channel.pair (((Code.index n).array c).pair ((alphabet.array (n-1)).array c))
  have capacity : (b^n)^c ≤ a * (n^c * (b^(n-1))^c) := by
    refine Code.count ((alphabet.array n).array c) store send ?_
    intro x y equal
    obtain ⟨msg,picture⟩ := Prod.mk.inj equal
    obtain ⟨mask,rest⟩ := Prod.mk.inj picture
    have share : Outside (holes x) x y := by
      apply public_eq
      change redact (holes x) x = redact (holes y) y at rest
      rw [← mask] at rest
      exact rest
    exact recovers _ x y share (Classical.choose_spec (hide x) y msg share)
  have split : b^n = b * b^(n-1) := by
    rw [← Nat.pow_succ',show (n-1).succ = n by omega]
  rw [split,Nat.mul_pow,← Nat.mul_assoc] at capacity
  exact Nat.le_of_mul_le_mul_right capacity (Nat.pow_pos (Nat.pow_pos base))

end Accelerando.Puncture
