import Accelerando.Schedule.Grant
import Accelerando.Results.Crucible.Calendar

namespace Accelerando.Crucible.Rhythm
open Joint Joint.Scoreboard V3.Conveyor
open Widen.Calendar (Board Script)

def play (a : Nat) (first : Bool) : List Bool → Script
  | [] => []
  | b :: bs => stretch a a (fixed first b bs.isEmpty) ++ play (a+4) false bs

abbrev Placed (a n : Nat) (s : Board) (z : Script) (code : Path) :=
  Grant rail 11 9 a n s seam z (sheet code)

theorem lift {s : Board} {z : Script} {u : Path} (a : Nat) (ok : Stamp s z u) :
    Placed a 4 s (stretch a a z) u := by
  obtain ⟨path,check,bill,age,last⟩ := ok
  exact Grant.buy a funded.cycle path
    ((Scoreboard.checked (names:=List.finRange 67) (by simp)).mp check) bill age last

theorem composed (bs : List Bool) (b first : Bool) (a : Nat) :
    Placed a (4*(b::bs).length) (start first) (play a first (b::bs)) (song first (b::bs)) := by
  induction bs generalizing b first a with
  | nil =>
    have eq : song first [b] = bar first b true := by simp [song,bar]
    rw [play,play,List.append_nil,eq]
    exact lift _ (stamps ..)
  | cons j js ih =>
    have eq : song first (b::j::js) = bar first b false ++ song false (j::js) := by
      simp [song,bar,List.append_assoc]
    rw [play,eq,show 4*(b::j::js).length = 4+4*(j::js).length by simp;omega]
    simpa only [Placed,sheet,List.map_append] using!
      (lift a (stamps first b false)).thenDo (ih j false _)

def beats (a g t : Nat) := play a true (switches g t)

theorem checked {x : Widen.Slice} {g t : Nat} (h : Fit x g t) (a : Nat) :
    Placed a (4*(t*g)) (empty 0) (beats a g t) (through g t) := by
  rw [beats,normalize h.stepped,← length g t h.stepped]
  have pos : 0 < (switches g t).length := by
    rw [length g t h.stepped]
    exact Nat.mul_pos h.trips h.stepped
  cases e : switches g t with
  | nil => rw [e] at pos; contradiction
  | cons b bs => exact composed bs b true a

end Accelerando.Crucible.Rhythm
