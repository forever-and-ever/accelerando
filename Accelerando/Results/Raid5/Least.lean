import Accelerando.Bounds.LeastWork
import Accelerando.Models.AccessLog
import Accelerando.Results.Raid5.Rendezvous

namespace Accelerando.Raid5.Arm.Wide
open AArch64

def readAt (i : Nat) : Sector := ((i / 2) % 4 + 1, i / 8 * 2 + i % 2)

private theorem once (page sector : Nat) (lo : 1 ≤ page) (hi : page ≤ 4)
    (inside : sector < 256) :
    ((List.range 1024).map readAt).count (page, sector) = 1 := by
  have unique : ((List.range 1024).map readAt).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.nodup_range (n := 1024))
    intro a b diff eq
    simp [readAt] at eq
    omega
  have member : (page,sector) ∈ (List.range 1024).map readAt := by
    refine List.mem_map.mpr ⟨sector / 2 * 8 + (page-1)*2 + sector%2,
      List.mem_range.mpr (by omega), ?_⟩
    simp [readAt]; omega
  rw [unique.count, if_pos member]

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

theorem stream : readKeys zero body.path = (List.range 1024).map readAt := by decide +kernel

theorem fullPairs : body.path.all (fun i => match i with
    | .load .. | .store .. => false
    | _ => true) = true := by decide +kernel

/-- Per-sector, not just aggregate. No constraints on the incoming vector
    contents, counter or previous output are required. -/
theorem exactAccesses (x : Raid5.Memory) (s : State) (start : entry s) :
    let log := accessLog x s body.path
    (∀ b k, 1 ≤ b → b ≤ 4 → k < 256 → log.1.count (b,k) = 1) ∧
    (∀ k < 256, log.2.count k = 1) := by
  dsimp only
  rw [accessLog_eq x checked start, stream]
  exact ⟨once, fun k hk => by
    rw [List.nodup_range.count, if_pos (List.mem_range.mpr hk)]⟩

theorem least : LeastWork Join.Eligible
    (fun t => demand Op.reads t.ops) (fun t => demand Op.writes t.ops)
    Join.trace 1024 256 := by
  refine ⟨Wide.admitted, by decide +kernel, by decide +kernel, ?_⟩
  intro t ok
  obtain ⟨a, b⟩ := traffic_iff.mp ok
  omega

theorem allTariffs {Cost : Type} [LE Cost] [Std.IsPreorder Cost]
    (f : Nat → Nat → Cost) (mono : LeastWork.Increasing f) :
    Optimal Join.Realizes Join.Eligible
      (fun t => f (demand Op.reads t.ops) (demand Op.writes t.ops))
      image (f 1024 256) :=
  least.optimal Join.realizes mono

end Accelerando.Raid5.Arm.Wide
