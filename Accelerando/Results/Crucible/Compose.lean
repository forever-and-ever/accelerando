import Accelerando.Results.Crucible.Calendar

namespace Accelerando.Crucible.Rhythm
open Joint Joint.Scoreboard V3.Conveyor
open Widen.Calendar (Board Script)

def play (a : Nat) (first : Bool) : List Bool → Script
  | [] => []
  | b :: bs => stretch a a (fixed first b bs.isEmpty) ++ play (a+4) false bs

structure Placed (a n : Nat) (s : Board) (z : Script) (code : Path) : Prop where
  path : Scoreboard.path z = sheet code
  order : Run (Scoreboard.advance a a s) (Scoreboard.advance (a+n) (a+n) seam) z
  paid : Voucher rail a n [] [] (plan z)
  age : Dwell 11 z
  ready : Service.From a (plan z)
  done : Done (plan z) (a+n+9)

variable {a n m : Nat} {s : Board} {z y : Script} {u w : Path}

theorem lift (a : Nat) (ok : Stamp s z u) :
    Placed a 4 s (stretch a a z) u := by
  obtain ⟨path,check,bill,age,last⟩ := ok
  have run := (Scoreboard.checked (names:=List.finRange 67) (by simp)).mp check
  refine ⟨(path_stretch a a z).trans path,?_,?_,age.move (Nat.le_refl _) (Nat.le_refl _),
    future a z,?_⟩
  · have shifted := run.delay a
    simpa only [Scoreboard.advance,Nat.add_assoc] using shifted
  · rw [translatedPlan]
    simpa only [Nat.mul_one,Nat.add_zero,List.map_nil] using Voucher.move funded.cycle a bill
  intro b mem
  exact Nat.le_trans (located _ _ last b mem) (by omega)

theorem Placed.thenDo (h : Placed a n s z u) (k : Placed (a+n) m seam y w) :
    Placed a (n+m) s (z++y) (u++w) := by
  refine ⟨?_,?_,?_,h.age.append k.age,?_,?_⟩
  · have append : Scoreboard.path (z++y) = Scoreboard.path z ++ Scoreboard.path y := List.map_append
    rw [append,h.path,k.path]
    simp [sheet]
  · rw [← Nat.add_assoc]
    exact h.order.append k.order
  · rw [plan_append]
    exact h.paid.join k.paid
  · rw [plan_append]
    intro b mem
    exact (List.mem_append.mp mem).elim (h.ready b)
      (fun here => Nat.le_trans (Nat.le_add_right ..) (k.ready b here))
  rw [plan_append]
  intro b mem
  exact (List.mem_append.mp mem).elim (fun here => Nat.le_trans (h.done b here) (by omega))
    (fun here => Nat.le_trans (k.done b here) (by omega))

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
    exact (lift a (stamps first b false)).thenDo (ih j false _)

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
