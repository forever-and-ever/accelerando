import Accelerando.Core.Valuation
import Accelerando.Results.Utf8.Mosaic.Rates

namespace Accelerando.Utf8.Mosaic
open X86 X86.SysV X86.Vex

inductive jump (v : Stream) (n : Nat) (wide : Bool) (rate : Nat) : Move Nat
  | coast {i} : eligible n i → jump v n wide rate i (i+2) (clearCost wide+3) (4*rate)
  | hit {i} : eligible n i → shines v i → jump v n wide rate i (i+2) 81 (4*rate)
  | late {i} : eligible n i → shines v (i+1) → jump v n wide rate i (i+3) 82 (6*rate)

variable {e : Slice.Entry} {v : Stream} {n rate peak gap : Nat} {wide : Bool}

theorem purse_iff {u} : Purse v n wide rate peak u ↔
    (∀ i, u i ≤ peak) ∧
      ∀ ⦃i j w c⦄, jump v n wide rate i j w c → u i+w ≤ u j+c := by
  constructor
  · intro p
    refine ⟨p.cap,?_⟩
    intro i j w c step
    cases step with
    | coast h => have := p.step _ h; omega
    | hit h a => have := p.first _ h a; omega
    | late h a => have := p.second _ h a; omega
  rintro ⟨cap,paid⟩
  exact ⟨cap,fun _ h => by have := paid (.coast h); omega,
    fun _ h a => by have := paid (.hit h a); omega,
    fun _ h a => by have := paid (.late h a); omega⟩

/-- Exact criterion for the sufficient schedule, not for the
    existence of *some* schedule. Include every subpath. -/
theorem bursts : (∃ u, Purse v n wide rate peak u) ↔
    ∀ ⦃i j w c⦄, Move.Path (jump v n wide rate) i j w c → w ≤ c+peak := by
  simp only [purse_iff,Move.bursts]

def flare (v : Stream) (n i : Nat) := 128*i+192 ≤ n ∧ shines v i

def Spaced (v : Stream) (n gap : Nat) :=
  ∀ i j, flare v n i → flare v n j → i+2 ≤ j → i+3+2*gap ≤ j

/-- Residual liability after an island. Adjacent bright cells
    cannot both be charged: a paid tile advances at least two. -/
private def Cooling (v : Stream) (n peak slack i debt : Nat) :=
  debt ≤ peak ∧ (debt = 0 ∨ ∃ a, flare v n a ∧ a+2 ≤ i ∧
    debt + ((i-a-2)/2)*slack ≤ peak)

theorem spaced (isolated : Spaced v n gap)
    (cover : clearCost wide+3 ≤ 4*rate)
    (buy : 81 ≤ peak+4*rate) (cool : peak ≤ gap*(4*rate-(clearCost wide+3))) :
    ∃ u, Purse v n wide rate peak u := by
  let slack := 4*rate-(clearCost wide+3)
  have cleared {i j d} (h : Cooling v n peak slack i d) (high : flare v n j)
      (later : i ≤ j) (close : j ≤ i+1) : d = 0 := by
    rcases h.2 with rfl|⟨a,due,before,paid⟩
    · rfl
    have distant := isolated a j due high (by omega)
    have := Nat.mul_le_mul_right slack (by omega : gap ≤ (i-a-2)/2)
    change peak ≤ gap*slack at cool
    omega
  simp only [purse_iff]
  apply Move.compress (Cooling v n peak slack) (fun i => ⟨Nat.zero_le _,.inl rfl⟩)
    (fun _ _ h => h.1)
  intro i j w c step d before
  cases step with
  | coast h =>
    refine ⟨d-slack,⟨by have := before.1;omega,?_⟩,by unfold slack;omega⟩
    by_cases gone : d ≤ slack
    · exact .inl (by omega)
    rcases before.2 with rfl|⟨a,lit,old,paid⟩
    · omega
    refine .inr ⟨a,lit,by omega,?_⟩
    rw [show (i+2-a-2)/2 = (i-a-2)/2+1 by omega,Nat.succ_mul]
    omega
  | hit h shine =>
    have high : flare v n i := ⟨by have := h.2;omega,shine⟩
    have := cleared before high (by omega) (by omega)
    exact ⟨peak,⟨Nat.le_refl _,.inr ⟨_,high,by omega,by simp⟩⟩,by omega⟩
  | late h shine =>
    have high : flare v n (i+1) := ⟨by have := h.2;omega,shine⟩
    have := cleared before high (by omega) (by omega)
    exact ⟨peak,⟨Nat.le_refl _,.inr ⟨_,high,by omega,by
      rw [show i+3-(i+1)-2=0 by omega];simp⟩⟩,by omega⟩

theorem slow (large : 21 ≤ rate) : Purse v n wide rate 0 (fun _ => 0) where
  cap _ := Nat.le_refl _
  step _ _ := by unfold clearCost;split <;> omega
  first _ _ _ := by omega
  second _ _ _ := by omega

end Accelerando.Utf8.Mosaic
