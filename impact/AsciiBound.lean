import Accelerando.Specs.Scan

/- Conditional read bound for the all-zero 4 KiB block. Replay and the sector
    budget are obligations of the machine and model, respectively. -/
namespace Ascii
abbrev Memory := Nat → BitVec 8

def sector (x : Memory) (s : Nat) (i : Fin 32) := x (32 * s + i.val)

def allAscii (base : Nat) (x : Memory) : Prop :=
  ∀ i, base ≤ i → i < base + 4096 → (x i).toNat < 128

theorem minCycles {base c : Nat} (offset : base % 32 = 16)
    (seen : List Nat)
    (replay : Accelerando.DeterminesAt sector (allAscii base) (fun _ => 0) seen)
    (capacity : seen.length ≤ 2 * c) : 65 ≤ c := by
  have agrees (m : Memory) :
      allAscii base m ↔ Accelerando.Scan.ascii base 4096 m = true := by
    simp only [Accelerando.Scan.ascii, decide_eq_true_eq, Accelerando.Scan.miss,
      Accelerando.Scan.high, decide_eq_false_iff_not, Nat.not_le]
    constructor
    · exact fun h i => h _ (by omega) (by omega)
    intro h k lo hi
    have bound := h ⟨k-base,by omega⟩
    simpa only [Nat.add_sub_of_le lo] using bound
  let d := Accelerando.Scan.asciiBasis (by decide : 0 < 32) base 4096
  have paid : d.keys.length ≤ 2 * c := by
    apply (d.budget _).mp
    refine ⟨seen,?_,capacity⟩
    intro y same
    have identical := replay y fun k h => by
      funext i
      simpa only [sector, Accelerando.sector, Nat.mul_comm 32 k] using congrFun (same k h) i
    exact ((agrees _).mp (by simp [allAscii])).trans
      ((agrees _).mp (identical.mp (by simp [allAscii]))).symm
  change (Accelerando.sectors 32 base 4096).length ≤ 2*c at paid
  simp [Accelerando.sectors] at paid
  omega

end Ascii
