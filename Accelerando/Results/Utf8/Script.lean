import Accelerando.Results.Utf8.Rhythm

namespace Accelerando.Utf8.Hot
open Joint Joint.Scoreboard Joint.Overhang Zen2 Zen2.Weir X86.Vex

def phrase (first : Bool) : Nat → List Op
  | 0 => stem first true
  | n+1 => stem first false ++ phrase false n

def script (phase first : Bool) (a : Nat) : Nat → Zen2.Weir.Tile
  | 0 => stretch a a (tile phase first true)
  | n+1 => stretch a a (tile phase first false) ++ script phase false (a+8) n

def span (phase : Bool) (n : Nat) := 8*(n+1)+phase.toNat

theorem append (xs ys : List Op) : core (xs++ys) = core xs ++ core ys := by
  simp [core,tapeOf,Station.core]

def Checked (phase out : Bool) (a b : Nat) (endState : Board) (z : Zen2.Weir.Tile)
    (ops : List Op) :=
  path z = core ops ∧
  Run (advance a a seam) (advance b b endState) z ∧
  Belt .front cap (tabulate debt) 19 a b phase out z

theorem sample (a : Nat) (phase first last : Bool) :
    Checked phase (next phase last) a (a+pitch phase last) (outlet last)
      (stretch a a (tile phase first last)) (stem first last) := by
  obtain ⟨same,ok,mark,stay⟩ := cell phase first last
  have run := (Scoreboard.checked (names:=List.finRange 34) (by simp)).mp ok
  refine ⟨(path_stretch ..).trans same,?_,
    Belt.start bank (.block phase first last) run mark stay a⟩
  simpa only [advance,Nat.add_assoc] using run.delay a

theorem release (phase first : Bool) (a n : Nat) :
    Checked phase (!phase) a (a+span phase n) (outlet true)
      (script phase first a n) (phrase first n) := by
  induction n generalizing a first with
  | zero =>
    rw [script,phrase]
    simpa only [span,pitch,Bool.and_true,next,if_true] using sample a phase first true
  | succ n ih =>
    have top := sample a phase first false
    rw [show pitch phase false = 8 by simp [pitch],show next phase false = phase by rfl] at top
    obtain ⟨firstPath,firstRun,firstBill⟩ := top
    obtain ⟨restPath,restRun,restBill⟩ := ih false (a+8)
    rw [show a+span phase (n+1) = a+8+span phase n by unfold span; omega,script,phrase]
    refine ⟨?_,firstRun.append restRun,firstBill.append restBill⟩
    rw [append,← firstPath,← restPath]
    exact List.map_append

theorem seated (phase : Bool) (a n : Nat) :
    placed .single (jobs (core (phrase true n))) (plan (script phase true a n)) := by
  obtain ⟨same,run,_⟩ := release phase true a n
  rw [← same]
  exact (run.weaken (s:=empty 0) ⟨Nat.zero_le _,fun _ => Nat.zero_le _⟩).placed

end Accelerando.Utf8.Hot
