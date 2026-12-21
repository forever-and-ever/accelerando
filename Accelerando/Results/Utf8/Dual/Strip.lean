import Accelerando.Results.Utf8.Dual.Tiles
import Accelerando.Schedule.Quarters

namespace Accelerando.Utf8.Dual
open Joint Joint.Scoreboard Zen2 Zen2.Weir

def strip (a : Nat) :=
  reel preTile 24 0 1 ++ reel firstTile 22 24 1 ++ reel pairTile 15 46 a ++
    reel bridgeTile 1 (60+15*a) 1 ++ reel Motif.turnTile 8 (61+15*a) 56 ++
    reel Motif.exitTile 16 (521+15*a) 1

def span (a : Nat) := 538+15*a

theorem placed (a : Nat) : Strip supply 15 0 (span a) (strip a) := by
  have prep := prePaid.2.wind 0 1
  have first := firstPaid.2.wind 24 1
  have main := pairPaid.2.wind 46 a
  have cross := transferPaid.2.wind (60+15*a) 1
  have rest := Motif.turnPaid.2.wind (61+15*a) 56
  have endAt := Motif.exitPaid.2.wind (521+15*a) 1
  rw [show 46+a*15+14 = 60+15*a by omega] at main
  rw [show 60+15*a+1*1+0 = 61+15*a by omega] at cross
  rw [show 61+15*a+56*8+12 = 521+15*a by omega] at rest
  have endBy : 521+15*a+1*16+0 ≤ span a := by unfold span; omega
  have done : Strip supply 15 (521+15*a) (span a) (reel Motif.exitTile 16 (521+15*a) 1) :=
    {endAt with
      order := endAt.order.loosen ⟨endBy,fun _ => endBy⟩
      drain := fun u mem => Nat.le_trans (endAt.drain u mem) endBy}
  exact ((((prep.append first (by decide)).append main (by omega)).append
    cross (by omega)).append rest (by omega)).append done (by unfold span; omega)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem retired (a : Nat) : Bounded .front 15 (span a) (strip a) := by
  have prep : Bounded .front 15 (24+8) preTile := by decide +kernel
  have first : Bounded .front 15 (22+4) firstTile := by decide +kernel
  have middle : Bounded .front 15 (15+15) pairTile := by decide +kernel
  have bridge : Bounded .front 15 (1+15) bridgeTile := by decide +kernel
  have rest : Bounded .front 15 (8+15) Motif.turnTile := by decide +kernel
  have last : Bounded .front 15 (16+1) Motif.exitTile := by decide +kernel
  have start := (prep.repeatAt 0 1).append (first.repeatAt 24 1) (by decide)
  have run := (start.append (middle.repeatAt 46 a) (by omega)).append
    (bridge.repeatAt (60+15*a) 1) (by omega)
  have exit := last.repeatAt (521+15*a) 1
  rw [show 521+15*a+1*16+1 = span a by unfold span; omega] at exit
  exact ((run.append (rest.repeatAt (61+15*a) 56) (by omega)).append exit (by unfold span; omega))

end Accelerando.Utf8.Dual
