import Accelerando.Results.Utf8.Dual.Tiles
import Accelerando.Schedule.Quarters

namespace Accelerando.Utf8.Dual
open Joint Joint.Scoreboard Zen2 Zen2.Weir

def prologue (z : Pitch) := reel (prep z) 24 0 1 ++ reel firstTile 22 24 1

def stage (z : Pitch) (t : Weir.Tile) (a : Nat) := prologue z ++ reel t 15 46 a

def exit (a : Nat) :=
  reel bridgeTile 1 (60+15*a) 1 ++ reel Motif.turnTile 8 (61+15*a) 56 ++
    reel Motif.exitTile 16 (521+15*a) 1

def strip (a : Nat) := stage .h28 pairTile a ++ exit a

def span (a : Nat) := 538+15*a

variable {t : Weir.Tile} {s : Board}

theorem perform (z : Pitch) (h : Pattern supply 15 15 14 s t) (a : Nat) :
    Strip supply 15 0 (60+15*a) (stage z t a) := by
  have prep := (prePaid z).2.wind 0 1
  have first := firstPaid.2.wind 24 1
  have main := h.wind 46 a
  rw [show 46+a*15+14 = 60+15*a by omega] at main
  exact (prep.append first (by decide)).append main (by omega)

theorem leave (a : Nat) : Strip supply 15 (60+15*a) (span a) (exit a) := by
  have cross := transferPaid.2.wind (60+15*a) 1
  have rest := Motif.turnPaid.2.wind (61+15*a) 56
  have endAt := Motif.exitPaid.2.wind (521+15*a) 1
  rw [show 60+15*a+1*1+0 = 61+15*a by omega] at cross
  rw [show 61+15*a+56*8+12 = 521+15*a by omega] at rest
  have endBy : 521+15*a+1*16+0 ≤ span a := by unfold span; omega
  have done : Strip supply 15 (521+15*a) (span a) (reel Motif.exitTile 16 (521+15*a) 1) :=
    {endAt with
      order := endAt.order.loosen ⟨endBy,fun _ => endBy⟩
      drain := fun u mem => Nat.le_trans (endAt.drain u mem) endBy}
  exact (cross.append rest (by omega)).append done (by unfold span; omega)

theorem placed (a : Nat) : Strip supply 15 0 (span a) (strip a) :=
  (perform .h28 pairPaid.2 a).append (leave a) (by unfold span; omega)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem retireStage (z : Pitch) (bound : Bounded .front 15 (15+15) t) (a : Nat) :
    Bounded .front 15 (61+15*a) (stage z t a) := by
  have prep : Bounded .front 15 (24+8) (prep z) := by cases z <;> decide +kernel
  have first : Bounded .front 15 (22+4) firstTile := by decide +kernel
  have start := (prep.repeatAt 0 1).append (first.repeatAt 24 1) (by decide)
  have main := bound.repeatAt 46 a
  rw [show 46+a*15+15 = 61+15*a by omega] at main
  exact start.append main (by omega)

theorem retireExit (a : Nat) : Bounded .front 15 (span a) (exit a) := by
  have bridge : Bounded .front 15 (1+15) bridgeTile := by decide +kernel
  have rest : Bounded .front 15 (8+15) Motif.turnTile := by decide +kernel
  have last : Bounded .front 15 (16+1) Motif.exitTile := by decide +kernel
  have run := bridge.repeatAt (60+15*a) 1
  have exit := last.repeatAt (521+15*a) 1
  rw [show 521+15*a+1*16+1 = span a by unfold span; omega] at exit
  exact ((run.append (rest.repeatAt (61+15*a) 56) (by omega)).append exit (by unfold span; omega))

theorem retired (a : Nat) : Bounded .front 15 (span a) (strip a) :=
  (retireStage .h28 (t:=pairTile) (by decide +kernel) a).append (retireExit a) (by unfold span; omega)

end Accelerando.Utf8.Dual
