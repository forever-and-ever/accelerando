import Accelerando.Bounds.Patch
import Accelerando.Results.Raid5.Least

namespace Accelerando.Raid5

def outputKey (i : Fin 4096) := 16384 + i.val

/-- Read and total traffic on every execution, including when the old
    output happens to equal the result. -/
def Contact {E : Type} (w : Nat) (r s : E → Nat) (tr : List E) :=
  16384 ≤ w * demand r tr ∧ 20480 ≤ w * (demand r tr + demand s tr)

private theorem varyOutput (x : Memory) (i : Fin 4096) :
    ∃ y : Memory, (∀ k, k ≠ outputKey i → x k = y k) ∧
      x (outputKey i) ≠ y (outputKey i) ∧ answer x i = answer y i := by
  refine ⟨fun k => if k = outputKey i then x k ^^^ 1 else x k,
    fun k h => by simp [h], ?_, ?_⟩
  · intro eq
    have bit := congrArg (fun v => v.getLsbD 0) eq
    simp at bit
  · have fixed (k : Nat) (small : k < 16384) :
        (if k = outputKey i then x k ^^^ 1 else x k) = x k :=
      if_neg (by unfold outputKey; omega)
    dsimp only [answer, rebuild]
    rw [fixed _ (by omega), fixed _ (by omega), fixed _ (by omega), fixed _ (by omega)]

theorem perCall {S E : Type} {w : Nat} {r s : E → Nat}
    {step : S → Adaptive.Action S Nat Octet (Fin 4096 → Option Octet) E w}
    {start : S} {x : Memory} {seen : List Nat} {ops : List E} {patch : Fin 4096 → Option Octet}
    (ok : Patch.Solves outputKey answer r step start)
    (ran : Adaptive.Exec (fun m : Memory => m) r step x start seen ops patch)
    (paid : Patch.Covers outputKey patch w s ops) :
    Contact w r s ops ∧ ∀ changed : List (Fin 4096), changed.Nodup →
      (∀ i ∈ changed, x (outputKey i) ≠ answer x i) → changed.length ≤ w * demand s ops := by
  have stable := Patch.replay ok ran
  obtain ⟨writes, covered, cost⟩ := paid
  have inputs : List.range 16384 ⊆ seen := fun k hk =>
    stable.mustRead (fun i => by
      have := List.mem_range.mp hk
      unfold outputKey; omega) (essential x k hk)
  have all : List.range 20480 ⊆ seen ++ writes := by
    intro k hk
    by_cases input : k < 16384
    · exact List.mem_append_left _ (inputs (List.mem_range.mpr input))
    have := List.mem_range.mp hk
    let i : Fin 4096 := ⟨k - 16384, by omega⟩
    have eq : k = outputKey i := by unfold outputKey i; simp; omega
    rw [eq, List.mem_append]
    exact (stable.readOrWrite i (varyOutput x i)).imp_right (covered i)
  constructor
  · have a := List.nodup_range.length_le_of_subset inputs
    have b := List.nodup_range.length_le_of_subset all
    simp only [List.length_range, List.length_append, ran.observations] at a b
    unfold Contact
    rw [Nat.mul_add]; omega
  · intro changed unique diff
    have uniq : (changed.map outputKey).Nodup := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun a => fun eq => a (Fin.ext (Nat.add_left_cancel eq))) unique
    have sub : changed.map outputKey ⊆ writes := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
      exact covered i (stable.mustWrite (diff i hi))
    simpa using Nat.le_trans (uniq.length_le_of_subset sub) cost

namespace Arm.Wide
open Neoverse AArch64

def Every (t : Schedule) := Contact 16 Op.reads Op.writes t.ops

theorem leastEvery : LeastWork Every (fun t => demand Op.reads t.ops)
    (fun t => demand Op.reads t.ops + demand Op.writes t.ops) Join.trace 1024 1280 := by
  refine ⟨?_, least.first, ?_, ?_⟩
  · unfold Every Contact; rw [least.first, least.second]; decide
  · rw [least.first, least.second]
  · intro t ok
    unfold Every Contact at ok
    omega

theorem everyFloor (c : Core) {t : Schedule} (h : Every t) {d : Nat}
    (changed : d ≤ 16 * demand Op.writes t.ops) :
    pressure (3 * 1280 + 2 * pressure d 16) (2 * c.scale) ≤ Rendezvous.price c t := by
  have cover := Locality.covers c t.toFootprint (Rendezvous.issue c t)
  apply Nat.le_trans _ cover
  unfold Resource.cycles
  rw [(Locality.service c).exactDemand]
  simp only [Locality.service, Shared.row]
  unfold Every Contact at h
  apply Nat.div_le_div_right
  unfold pressure
  omega

end Arm.Wide
end Accelerando.Raid5
