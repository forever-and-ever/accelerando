import Accelerando.Results.Utf8.Brake.Trigger

namespace Accelerando.Utf8.Brake.Squash
open Joint Joint.Scoreboard Zen2 Zen2.Weir X86.Vex
open Dual (pairs tagged)
open Station (Receipt)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable (z : Pitch) {q k i : Nat} {x : Fresh.Data}

def gate := Station.tile (tape 0 (code (check z))) [(0,11),(0,14)]

/-- Stamp the check itself, not just the memory operands in its vicinity. -/
theorem stamp (b q : Nat) :
    Receipt (tagged q b (code (check z))) (gate z) [] ∧
    (gate z).length = 2 ∧ tile = gate z ++ tile.drop 2 ∧
    ((gate z)[1]?).map (fun beat => (beat.enter,beat.issue,beat.back.finish)) = some (0,14,15) := by
  rw [Dual.quiet]
  cases z <;> decide +kernel

theorem unfoldTurn (b q i : Nat) :
    ∃ ghost, record z (b*64) (q*64) i = code (check z) ++ ghost := by
  rw [record]
  simp only [List.append_assoc]
  exact ⟨_,rfl⟩

theorem takeTurn (b q i : Nat) (lt : i < k) :
    ∃ rest, front z b q k = front z b q i ++ code (check z) ++ rest := by
  obtain ⟨ghost,eq⟩ := unfoldTurn z b q i
  rw [show k = i+(k-i-1+1) by omega,splice,turns,eq]
  simp only [List.append_assoc]
  exact ⟨_,rfl⟩

def predicted (b q : Nat) := route z (b*64) (q*64) (pairs q)

/-- The erased segment is a prefix of the same predicted continuation
    on a fully valid slice. Recovery rejoins only at the real exit. -/
def Projection (actual issued forecast : List Event) :=
  ∃ before ghost cleanup rest,
    actual = before ++ cleanup ∧ issued = before ++ ghost ++ cleanup ∧
    forecast = before ++ ghost ++ rest

theorem projection (b : Nat) (big : 512 ≤ q) (fits : k ≤ pairs q) :
    Projection (route z (b*64) (q*64) k) (physical z b q k) (predicted z b q) := by
  by_cases h : k < pairs q
  · obtain ⟨ghost,eq⟩ := unfoldTurn z b q k
    let head := front z b q k ++ code (check z)
    have short : front z b q (k+1) = head ++ ghost := by
      rw [splice,turns,turns,List.append_nil,eq,← List.append_assoc]
    have all : front z b q (pairs q) = front z b q (k+1) ++
        turns z (b*64) (q*64) (k+1) (pairs q-(k+1)) := by
      rw [← splice, Nat.add_sub_of_le h]
    refine ⟨head,ghost,code stop,turns z (b*64) (q*64) (k+1) (pairs q-(k+1)) ++
      finish z (b*64) (q*64) (pairs q),?_,?_,?_⟩
    · rw [route,finish,Dual.count big,if_pos h,← List.append_assoc]; rfl
    · rw [physical,if_pos h,short]
    change front z b q (pairs q) ++ _ = _
    rw [all,short,List.append_assoc (head++ghost)]
  rw [show k = pairs q by omega,physical,if_neg (Nat.lt_irrefl _)]
  refine ⟨predicted z b q,[],[],[],?_⟩
  simp [predicted]

theorem gates (b : Nat) (big : 512 ≤ q) (fits : k ≤ pairs q) (lt : i < pairs q)
    (under : i ≤ k) :
    ∃ (events : List Event) (jobs : Weir.Tile),
      route z (b*64) (q*64) k = front z b q i ++ code (check z) ++ events ∧
      (chart z q k).tile =
        Dual.stage z tile i ++ Scoreboard.stretch (46+15*i) (46+15*i) (gate z) ++ jobs := by
  have head : ∃ r, route z (b*64) (q*64) k = front z b q i ++ code (check z) ++ r := by
    rcases Nat.eq_or_lt_of_le under with h|h
    · subst k
      exact ⟨code stop,by rw [route,finish,Dual.count big,if_pos lt,← List.append_assoc]; rfl⟩
    obtain ⟨rest,eq⟩ := takeTurn z b q i h
    refine ⟨rest ++ finish z (b*64) (q*64) k,?_⟩
    change front z b q k ++ _ = _
    rw [eq,← List.append_assoc]
  obtain ⟨rest,same⟩ := head
  have next : ∃ n tail, i < n ∧ (chart z q k).tile = Dual.stage z tile n ++ tail := by
    rw [chart]
    split
    · exact ⟨k+1,_,by omega,rfl⟩
    exact ⟨k,_,by omega,rfl⟩
  obtain ⟨n,tail,lo,row⟩ := next
  rw [show n = i+(n-i-1+1) by omega,stage,reel] at row
  have start := (stamp z b q).2.2.1
  have first : Scoreboard.stretch (46+15*i) (46+15*i) tile =
      Scoreboard.stretch (46+15*i) (46+15*i) (gate z) ++
      Scoreboard.stretch (46+15*i) (46+15*i) (tile.drop 2) := by
    conv => lhs; rw [start]
    exact List.map_append
  rw [first] at row
  rw [row]
  refine ⟨rest,?_⟩
  simp only [List.append_assoc,same,true_and]
  exact ⟨_,rfl⟩

theorem verdict (b : Nat) (big : 512 ≤ q) (lt : i < pairs q) (under : i ≤ cutAt b q x) :
    (¬ Dual.surveyed (offset b x) (q*64) i) ↔ i = cutAt b q x := by
  have stop := checked b x big
  constructor
  · intro no
    exact Nat.le_antisymm under (Nat.le_of_not_gt (fun h => no (stop.passed _ h)))
  rintro rfl
  exact stop.failed (by rw [Dual.count big]; exact lt)

end Accelerando.Utf8.Brake.Squash
