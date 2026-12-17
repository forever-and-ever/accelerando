import Accelerando.Bounds.Observation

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
  have must : (List.range' (base / 32) 129).length ≤ seen.length := by
    apply replay.count (List.nodup_range' 1 (by decide))
    intro s hs
    simp only [List.mem_range'] at hs
    let addr := max base (32*s)
    refine ⟨fun k => if k = addr then 255 else 0, ?_, ?_⟩
    · intro t ne
      funext i
      have miss : 32*t + i.val ≠ addr := by unfold addr; omega
      simp [sector, miss]
    · intro eq
      have zero : allAscii base (fun _ => 0) := by simp [allAscii]
      have bad := (eq.mp zero) addr (Nat.le_max_left _ _) (by unfold addr; omega)
      simp at bad
  simp only [List.length_range'] at must
  omega

end Ascii
