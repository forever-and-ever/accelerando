/- A proposed stress test for a 64×64 AV1 predictor. The store limit
   and its applicability to hardware are hypotheses, not conclusions. -/
namespace Accelerando.Prep

abbrev Block := Fin 4096 → Fin 256
abbrev Patch := Nat × Int  -- transition, first output byte

/-- Low byte of the little-endian signed 16-bit sample 16x. -/
def low (x : Fin 256) : Nat := (16 * x.val) % 256

/-- Exempt zeros, high bytes and the first call. Each remaining change
    must be covered by a 16-byte interval on that transition. -/
def Covers (src : Nat → Block) (n : Nat) (writes : List Patch) : Prop :=
  ∀ t < n, ∀ i, low (src (t+1) i) ≠ low (src t i) → low (src (t+1) i) ≠ 0 →
    ∃ p ∈ writes, p.1 = t ∧ p.2 ≤ 2 * (i.val : Int) ∧ 2 * (i.val : Int) < p.2 + 16

def Stress (src : Nat → Block) (n : Nat) : Prop :=
  ∀ t < n, ∀ i : Fin 4096, i.val % 8 = 0 →
    low (src (t+1) i) ≠ low (src t i) ∧ low (src (t+1) i) ≠ 0

example (n : Nat) : Stress (fun t _ => if t % 2 = 0 then 1 else 2) n := by
  intro t _ _ _
  dsimp only
  split <;> split <;> first | omega | decide

/-- At most one marked position per patch, even at arbitrary alignment. -/
theorem work {src : Nat → Block} {n : Nat} {writes : List Patch}
    (input : Stress src n) (paid : Covers src n writes) : 512 * n ≤ writes.length := by
  let mark := fun (p : Patch) => 512 * p.1 + ((p.2 + 15) / 16).toNat
  have sub : List.range (512 * n) ⊆ writes.map mark := by
    intro j hj
    have := List.mem_range.mp hj
    let i : Fin 4096 := ⟨8 * (j % 512), by omega⟩
    have live := input (j / 512) (by omega) i (by simp [i])
    obtain ⟨p, mem, step, lo, hi⟩ := paid _ (by omega) i live.1 live.2
    apply List.mem_map.mpr
    refine ⟨p, mem, ?_⟩
    dsimp [mark, i] at *
    omega
  simpa using List.nodup_range.length_le_of_subset sub

/-- Gross user cycles for a window of 131072 calls. The hypothesis grants
    52/25 logical patches per cycle and a further 256 per window. -/
theorem margin {src : Nat → Block} {writes : List Patch} {reference rival : Nat}
    (input : Stress src 131071) (paid : Covers src 131071 writes)
    (rate : 25 * writes.length ≤ 52 * rival + 25 * 256)
    (goal : reference ≤ 270 * 131072) : 10 * reference ≤ 11 * rival := by
  have := work input paid
  omega

#print axioms Accelerando.Prep.margin
end Accelerando.Prep
