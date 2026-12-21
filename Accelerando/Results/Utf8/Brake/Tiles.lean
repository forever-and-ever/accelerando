import Accelerando.Results.Utf8.Brake.Text
import Accelerando.Results.Utf8.Dual.Tiles

namespace Accelerando.Utf8.Brake
open Joint Joint.Scoreboard Zen2 Zen2.Weir X86.Vex
open Dual (wing rightOps)
open Station (Receipt Record)

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def leftOps := tape 0 (group 64 0 (left .h28))
def issue (a b c d x y : Nat) :=
  tape 0 (code (check .h28)) ++ leftOps.map (wing a b x) ++
    rightOps.map (wing c d y) ++ tape 0 (code [loop .h28])

def probes (a b c d x y : Nat) : Record Nat :=
  [(.demand [b],6),(.demand [a,b],1),(.demand [a,b],0),(.demand [a,b],2),
   (.demand [a,b],5),(.demand [b],3),(.demand [b],4),(.demand [b],4),
   (.demand [b],6),(.demand [b],7),(.request x,5),
   (.demand [d],7),(.demand [c,d],10),(.demand [c,d],9),(.demand [c,d],8),
   (.request y,8),(.demand [c,d],12),(.demand [d],14),(.demand [d],13),
   (.demand [d],11),(.demand [d],13),(.demand [d],14)]

def tile := Station.tile (issue 0 1 2 3 0 1) <|
  [0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,3,4,
     4,4,4,4,4,4,4,4,5,5,5,5,5,6,6,6,6,6,7,7,7,7,7,7,7,8,8,
     8,8,8,8,8,8,9,9,9,9,9,10,10,10,10,11,11,11,11,11,11,11,12,12,12,12,12,
     12,12,13,13,13,13,13,14,14,14,14,14].zip
    [11,14,6,11,1,10,0,10,2,12,2,5,13,13,12,4,14,13,15,14,3,15,16,17,3,8,5,
     4,9,4,9,6,11,7,13,5,9,10,12,11,16,14,12,14,15,9,16,20,7,15,10,17,9,16,
     8,17,8,12,19,16,18,9,18,19,20,17,20,21,22,23,14,19,13,18,11,18,13,22,14,21,20,
     19,14,23,21,22,21,16,22,23,24,25,21]

private def carry : Board := ⟨0,fun r =>
  if r.val = 6 ∨ r.val = 9 ∨ r.val = 16 then 2 else
  if r.val = 17 then 11 else if r.val = 33 then 4 else
  if 18 ≤ r.val ∧ r.val ≤ 24 then 11 else 0⟩

theorem paid : Receipt (issue 0 1 2 3 0 1) tile (probes 0 1 2 3 0 1) ∧
    Pattern supply 15 15 14 carry tile :=
  Motif.inspect (by decide +kernel)

def reject := tape 0 (code (check .h28) ++ code stop)
def quit := Station.tile reject <| [0,0,0,0].zip [0,3,4,5]

theorem quitPaid : Receipt reject quit [] ∧
    Pattern supply 15 16 0 (empty 0) quit := Motif.inspect (by decide +kernel)

end Accelerando.Utf8.Brake
