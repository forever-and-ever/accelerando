import Accelerando.Results.Crucible.Calendar

namespace Accelerando.Crucible.Rhythm
open Joint Joint.Scoreboard V3.Conveyor
open Widen.Calendar (Board Script)

def script : Refrain Bool AArch64.Stencil.Reg Port :=
  ⟨4,sheet introCode,sheet ∘ spine,sheet leaveCode,fixed⟩

abbrev Placed (a n : Nat) (s : Board) (z : Script) (code : Path) :=
  Grant rail 11 9 a n s seam z (sheet code)

theorem lift {s : Board} {z : Script} {u : Path} (a : Nat) (ok : Stamp s z u) :
    Placed a 4 s (stretch a a z) u := by
  obtain ⟨path,check,bill,age,last⟩ := ok
  exact Grant.buy a funded.cycle path
    ((Scoreboard.checked (names:=List.finRange 67) (by simp)).mp check) bill age last

def beats (a g t : Nat) := script.play a true (switches g t)

theorem checked {x : Widen.Slice} {g t : Nat} (h : Fit x g t) (a : Nat) :
    Placed a (4*(t*g)) (empty 0) (beats a g t) (through g t) := by
  have barOk (t : Nat) (first b last : Bool) :
      Grant rail 11 9 t script.width (if first then empty 0 else seam) seam
        (stretch t t (script.tile first b last)) (script.bar first b last) := by
    have one := lift t (stamps first b last)
    cases first <;> cases last <;>
      simpa [script,Refrain.bar,bar,Placed,sheet,start] using! one
  have step := switches_length g t h.stepped
  have live : 0 < (switches g t).length := step.symm ▸ Nat.mul_pos h.trips h.stepped
  have all := script.sequence barOk a _ live
  rw [step] at all
  rw [normalize h.stepped]
  simpa [script,Refrain.song,Placed,beats,song,sheet,List.map_flatMap,Function.comp_def] using! all

end Accelerando.Crucible.Rhythm
