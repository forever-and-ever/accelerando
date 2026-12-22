import Accelerando.Results.Utf8.Motif
import Accelerando.Results.Utf8.Dual.Rank

namespace Accelerando.Utf8.Dual
open Joint Joint.Scoreboard Zen2 Zen2.Weir X86.Vex
open Station (Receipt Record)

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- One named request per rank. The two physical addresses are
    checked against the warm-up trace at each actual length. -/
def invite (i : Nat) : Nat → Tape
  | 0 => []
  | m+1 =>
    decode (.hint {base := 7,disp := 64*(i : Int)}) false (.request (2*i)) ++
    decode (.hint {base := 1,disp := 64*(i : Int)-64}) false (.request (2*i+1)) ++
    invite (i+1) m

def frontAt (z : Pitch) := tape 0 (code entry ++ code (point z)) ++ invite 0 (z.lead+1)

def pre := frontAt .h28

def preTile := Station.tile pre <|
  [0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,4,4,4,4,5,5,
     5,5,6,6,6,6,7,7,7,7,8,8,8,8,9,9,9,9,10,10,10,10,11,11,11,11,
     12,12,12,12,13,13,13,13,14,14,14,14,15,15,15,15,16,16].zip
    [0,1,0,0,0,1,1,2,3,4,2,5,2,5,2,5,3,5,3,6,4,6,4,6,7,7,
     7,8,8,8,9,9,9,10,10,10,11,11,11,12,12,12,13,13,13,14,14,14,15,15,15,16,
     16,16,17,17,17,18,18,18,19,19,19,20,20,20,21,21,21,22]

def permits : Record Nat :=
  ((List.range 58).map Probe.request).zip <|
    [2,5,2,5,3,5,3,6,4,6,4,6,7,7,7,8,8,8,9,9,9,10,10,10,11,11,11,12,12,
     12,13,13,13,14,14,14,15,15,15,16,16,16,17,17,17,18,18,18,19,19,19,
     20,20,20,21,21,21,22]

def announced (z : Pitch) := permits.take (2*z.lead+2)

def prep (z : Pitch) := preTile.take (14+2*z.lead)

theorem prePaid (z : Pitch) : Receipt (frontAt z) (prep z) (announced z) ∧
    Pattern supply 15 24 0 (empty 0) (prep z) :=
  Motif.inspect (by cases z <;> decide +kernel)

def initial := tape 0 (code Text.tables ++ group 0 0 head)

def firstTile := Station.tile initial <|
  [0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,6,6,
     6,6,6,7,7,7,7,7,7,7,7,8,8,8,8,9,9,9,9,10,10,10].zip
    [0,0,1,1,2,2,3,3,8,11,11,12,12,8,12,13,12,9,13,14,14,13,10,15,16,17,
     18,6,11,7,13,7,14,8,15,8,14,15,15,16,16,16,17,18,19,20,21,10]

def reads : Record Nat :=
  [(.demand [0],3),(.demand [0],6),(.demand [0],7),
    (.demand [0],7),(.demand [0],8),(.demand [0],8)]

theorem firstPaid : Receipt initial firstTile reads ∧
    Pattern supply 15 22 0 (empty 0) firstTile :=
  Motif.inspect (by decide +kernel)

def leftOps := tape 0 (group 64 0 first ++ group 64 0 second)
def rightOps := tape 0 (group 64 0 third ++ group 64 0 fourth)

def wing (p c h : Nat) := Station.relabel (G:=Reg) (R:=Port)
  (fun j : Nat => if j = 0 then p else c) (fun _ => h)

def issue (a b c d x y : Nat) :=
  leftOps.map (wing a b x) ++ rightOps.map (wing c d y) ++ tape 0 (code [loop])

def probes (a b c d x y : Nat) : Record Nat :=
  [(.demand [b],4),(.demand [a,b],0),(.demand [a,b],1),(.demand [a,b],2),
   (.demand [a,b],3),(.demand [b],4),(.demand [b],5),(.demand [b],5),
   (.demand [b],6),(.request x,4),(.demand [b],6),
   (.demand [d],11),(.demand [c,d],7),(.demand [c,d],8),(.demand [c,d],9),
   (.request y,8),(.demand [c,d],10),(.demand [d],11),(.demand [d],12),
   (.demand [d],12),(.demand [d],13),(.demand [d],13)]

def pairTile := Station.tile (issue 0 1 2 3 0 1) <|
  [0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,3,
     4,4,4,4,4,4,4,4,4,5,5,5,5,5,6,6,6,6,6,7,7,7,7,7,7,8,
     8,8,8,8,8,8,8,9,9,9,9,9,10,10,10,10,11,11,11,11,11,11,11,12,12,12,
     12,12,12,12,13,13,13,13,13,14,14,14,14,14].zip
    [4,9,0,7,1,9,2,11,2,3,10,10,8,1,14,11,12,11,3,12,14,15,17,3,4,13,
     5,12,5,10,6,15,4,6,13,14,13,9,19,16,14,15,7,18,19,20,21,11,16,7,15,8,
     17,9,20,8,10,17,18,16,15,21,17,18,19,20,22,23,24,11,16,12,18,12,21,13,23,13,
     19,20,22,19,25,23,22,21,13,24,26,27,28,21]

private def carry : Board := ⟨0,fun r =>
  if r.val = 1 then 5 else if r.val = 2 then 1 else
  if 17 ≤ r.val ∧ r.val ≤ 24 ∨ r.val = 33 then 14 else 0⟩

theorem pairPaid : Receipt (issue 0 1 2 3 0 1) pairTile (probes 0 1 2 3 0 1) ∧
    Pattern supply 15 15 14 carry pairTile :=
  Motif.inspect (by decide +kernel)

def bridge := tape 0 (code reset ++ code [tail])

def bridgeTile := Station.tile bridge <|
  [0,0,0,0].zip
    [0,0,0,0]

theorem transferPaid : Receipt bridge bridgeTile [] ∧
    Pattern supply 15 1 0 (empty 0) bridgeTile :=
  Motif.inspect (by decide +kernel)

end Accelerando.Utf8.Dual
