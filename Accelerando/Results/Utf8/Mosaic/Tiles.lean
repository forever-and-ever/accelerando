import Accelerando.Models.Zen2.Canopy
import Accelerando.Results.Utf8.Mosaic.Bridge

namespace Accelerando.Utf8.Mosaic

open Joint Joint.Scoreboard X86.Vex Zen2 Zen2.Weir

def span (p : Nat) := Guard.blockTo base p ++ code Guard.stride
def short (p n : Nat) :=
  code entry ++ code (Text.entry ++ [Text.direct]) ++ prelude p n ++ Utf8.header p
def landing (p : Nat) := Guard.blockTo base p ++ code Guard.yes
def bend (p : Nat) := span p ++ code Guard.clamp
def spark (p : Nat) := Guard.checked p ++ code [.branch .above base true]

abbrev Cost := Fare (G:=Reg) supply .front 19
abbrev Cycle := Fare.Loop (G:=Reg) supply .front 19

namespace Price
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- Run lengths of the rename groups, then issue tick per job. -/
private def pin (xs : Script) (groups issue : List Nat) : Weir.Tile :=
  let front := groups.zipIdx.flatMap fun g => List.replicate g.1 g.2
  xs.zipWith (fun op t => ⟨op,t.1,t.2⟩) (front.zip issue)

private def Check (xs : Script) (p d : Nat) (s : Board) (z : Weir.Tile) :=
  0 < p ∧ s.door ≤ d ∧ (∀ r ∈ List.finRange 34, s.atName r ≤ d) ∧ path z = xs ∧
    Scoreboard.check (List.finRange 34) s (advance p p s) z ∧ Dwell 19 z ∧
    Fits supply (footprint (.periodic p) (plan z)) ∧ Cadence.Immediate (plan z) ∧
    Done (plan z) (p+d) ∧ Bounded .front 19 (p+(d+19)) z

private instance (xs : Script) (p d : Nat) (s : Board) (z : Weir.Tile) :
    Decidable (Check xs p d s z) := by unfold Check; infer_instance

private theorem rate {xs : Script} {p d : Nat} (s : Board) (z : Weir.Tile)
    (ok : Check xs p d s z) : Cycle xs p d :=
  Fare.inspect (names:=List.finRange 34) (s:=s) (z:=z) (by simp) (fun _ _ => rfl) ok

private theorem single {xs : Script} {p : Nat} (s : Board) (z : Weir.Tile)
    (ok : Check xs p 0 s z) : Cost xs p :=
  (rate s z ok).once

def coastN := canopy false ((pass 64).map Event.op)

private def coastNTile := pin coastN
    [8,5,6,5]
    [0,1,7,1,2,8,2,8,9,10,13,14,3,3,4,9,4,9,10,11,14,15,4,8]

theorem coastNPaid : Cycle coastN 4 12 :=
  rate (⟨0,fun r => match r.val with
    | 1 => 10
    | 16 => 1
    | 18 => 7
    | 19 => 6
    | 33 => 5
    | _ => 0⟩) coastNTile (by decide +kernel)

def coastW := canopy true ((pass 64).map Event.op)

private def coastWTile := pin coastW
    [4,6,0,0,0,4,6,4]
    [0,1,10,2,3,11,4,11,13,15,18,19,5,6,7,15,8,15,16,17,20,21,7,16]

theorem coastWPaid : Cycle coastW 8 14 :=
  rate (⟨0,fun r => match r.val with
    | 1 => 12
    | 18 => 9
    | 19 => 8
    | 33 => 7
    | _ => 0⟩) coastWTile (by decide +kernel)

def spanN := canopy false ((span 0).map Event.op)

private def spanNTile := pin spanN
    [6,8,8,8,5,4]
    [1,0,0,6,1,6,2,7,2,7,3,8,3,8,4,9,4,9,5,10,5,10,6,11,6,11,7,12,
      7,12,13,14,17,18,11,14,5,12,13]

theorem spanNPaid : Cycle spanN 8 11 :=
  rate (⟨0,fun r => match r.val with
    | 0 => 9
    | 6 => 4
    | 16 => 5
    | 17 => 6
    | 18 => 5
    | 33 => 4
    | _ => 0⟩) spanNTile (by decide +kernel)

def spanW := canopy true ((span 0).map Event.op)

private def spanWTile := pin spanW
    [2,2,4,0,0,2,6,0,0,2,2,2,2,6,5,4]
    [0,1,2,9,3,13,4,13,5,14,6,17,7,17,8,18,9,18,10,19,11,19,12,20,13,20,14,21,
      15,22,23,24,27,28,14,18,15,16,17]

theorem spanWPaid : Cycle spanW 16 13 :=
  rate (⟨0,fun r => match r.val with
    | 0 => 11
    | 16 => 1
    | 17 => 8
    | 18 => 7
    | 33 => 6
    | _ => 0⟩) spanWTile (by decide +kernel)

def turn := canopy true ((roundLog 64 128).map Event.op)

private def turnTile := pin turn
    [9,6,5,1,5,2,5,6,4,5]
    [5,12,3,10,4,12,2,14,9,1,8,13,11,10,15,12,11,14,19,16,17,18,19,4,6,13,7,14,
      8,16,10,17,7,9,16,14,15,10,18,16,17,15,8,17,18,19,20,9]

theorem turnPaid : Cycle turn 10 11 :=
  rate (⟨0,fun r => match r.val with
    | 2 => 1
    | 7 => 1
    | 17 => 11
    | 20 => 8
    | 21 => 9
    | 23 => 10
    | 24 => 7
    | 33 => 6
    | _ => 0⟩) turnTile (by decide +kernel)

def dock := canopy true ((ending 64).map Event.op)

private def dockTile := pin dock
    [6,2]
    [0,1,8,9,10,13,10,2]

theorem dockPaid : Cost dock 14 :=
  single (empty 0) dockTile (by decide +kernel)

def tailStart := canopy true (finish)

private def tailStartTile := pin tailStart
    [4]
    [0,0,1,2]

theorem tailStartPaid : Cost tailStart 3 :=
  single (empty 0) tailStartTile (by decide +kernel)

def trunk := canopy true ((short 0 512).map Event.op)

private def trunkTile := pin trunk
    [5,5,4,5,4,4,4,4,6,7,4,4,3]
    [0,1,0,0,0,2,1,3,1,1,2,2,3,3,4,4,3,5,12,15,15,16,16,12,16,17,16,13,
      17,18,18,17,14,19,20,21,22,8,15,9,17,10,18,11,19,12,19,19,20,20,21,20,21,22,23,24,
      25,12,12]

theorem trunkPaid : Cost trunk 26 :=
  single (empty 0) trunkTile (by decide +kernel)

def yes := canopy true ((landing 0).map Event.op)

private def yesTile := pin yes
    [6,8,8,6,2,1,0,0,1,1,5,1]
    [0,1,2,9,3,10,4,11,5,12,6,13,7,14,8,15,9,16,10,17,11,18,12,19,13,20,14,21,
      15,22,23,24,27,28,10,11,10,24,16]

theorem yesPaid : Cost yes 29 :=
  single (empty 0) yesTile (by decide +kernel)

def shift := canopy true ((bend 0).map Event.op)

private def shiftTile := pin shift
    [6,8,8,6,2,1,0,0,1,1,5,4]
    [0,1,2,9,3,10,4,11,5,12,6,13,7,14,8,15,9,16,10,17,11,18,12,19,13,20,14,21,
      15,22,23,24,27,28,10,11,10,11,12,11,11,13]

theorem shiftPaid : Cost shift 29 :=
  single (empty 0) shiftTile (by decide +kernel)

def alarm := canopy true ((spark 0).map Event.op)

private def alarmTile := pin alarm
    [6,8,8,6,2,1,0,0,1,1,1]
    [0,1,2,9,3,10,4,11,5,12,6,13,7,14,8,15,9,16,10,17,11,18,12,19,13,20,14,21,
      15,22,23,24,27,28]

theorem alarmPaid : Cost alarm 29 :=
  single (empty 0) alarmTile (by decide +kernel)

def entry := canopy true (Guard.entry)

private def entryTile := pin entry
    [2]
    [0,1]

theorem entryPaid : Cost entry 2 :=
  single (empty 0) entryTile (by decide +kernel)

def bad := canopy true (reject)

private def badTile := pin bad
    [2]
    [0,0]

theorem badPaid : Cost bad 5 :=
  single (empty 0) badTile (by decide +kernel)

def test := canopy true (reserve)

private def testTile := pin test
    [2]
    [0,1]

theorem testPaid : Cost test 2 :=
  single (empty 0) testTile (by decide +kernel)

def head := canopy true ((header 0).map Event.op)

private def headTile := pin head
    [5,4,5,4,4,4,4,6,7,4,4,7,7,4,4,7,6,4,4,8,5,4,5,8,4,4,6,7,
      4,4,7,6,4,3,7,6,4,2,1,7,6,4,3,1,1,0,0,1,1]
    [0,1,0,0,0,1,1,2,2,3,3,2,4,11,14,14,15,15,11,15,16,15,12,16,17,17,16,13,
      18,19,20,21,7,14,8,16,9,17,10,18,11,18,18,19,19,20,19,20,21,22,23,24,11,11,12,20,
      13,21,14,21,15,22,16,23,22,22,23,23,24,24,25,26,27,28,17,24,18,25,19,26,20,27,21,28,
      25,26,28,27,29,27,28,30,31,32,22,29,23,30,24,31,25,32,26,33,30,31,33,32,34,32,33,35,
      36,37,27,34,28,35,29,36,30,37,31,38,35,36,38,37,39,37,38,40,41,42,32,39,33,40,34,41,
      35,42,36,43,40,41,43,42,44,42,43,45,46,47,37,44,38,45,39,46,40,47,41,48,45,46,48,47,
      49,47,48,50,51,52,42,49,43,50,44,51,45,52,46,53,50,51,53,52,54,52,53,55,56,57,47,54,
      48,55,49,56,50,57,51,58,55,55,56,58,57,59,57,58,60,61,62,63,66]

theorem headPaid : Cost head 67 :=
  single (empty 0) headTile (by decide +kernel)

def left := canopy true ((patch 64 false).map Event.op)

private def leftTile := pin left
    [8,6,8,4,4,6,7,4,4,7,6,4,4,8,5,4,2,7,6,4,2,1,7,6,4,2,1,7,
      6,4,2,1,7,6,4,3,1,1,0,0,1,1]
    [0,1,8,2,3,10,4,11,12,13,16,17,5,12,6,13,7,14,8,15,9,16,13,14,16,15,17,15,
      16,18,19,20,10,17,11,18,12,19,13,20,14,21,18,19,21,20,22,20,21,23,24,25,15,22,16,23,
      17,24,18,25,19,26,23,24,26,25,27,25,26,28,29,30,20,27,21,28,22,29,23,30,24,31,28,29,
      31,30,32,30,31,33,34,35,25,32,26,33,27,34,28,35,29,36,33,34,36,35,37,35,36,38,39,40,
      30,37,31,38,32,39,33,40,34,41,38,39,41,40,42,40,41,43,44,45,35,42,36,43,37,44,38,45,
      39,46,43,44,46,45,47,45,46,48,49,50,40,47,41,48,42,49,43,50,44,51,48,48,49,51,50,52,
      50,51,53,54,55,56,59]

theorem leftPaid : Cost left 60 :=
  single (empty 0) leftTile (by decide +kernel)

def right := canopy true ((patch 64 true).map Event.op)

private def rightTile := pin right
    [8,5,6,5,8,5,4,5,8,4,4,6,7,4,3,1,7,6,4,2,1,7,6,4,2,1,7,6,
      4,2,1,7,6,4,2,1,7,6,4,3,1,1,0,0,1,1]
    [0,1,8,2,3,10,4,11,12,13,16,17,5,6,7,14,8,15,16,17,20,21,3,4,9,16,10,17,
      11,18,12,19,13,20,17,18,20,19,21,19,20,22,23,24,14,21,15,22,16,23,17,24,18,25,22,23,
      25,24,26,24,25,27,28,29,19,26,20,27,21,28,22,29,23,30,27,28,30,29,31,29,30,32,33,34,
      24,31,25,32,26,33,27,34,28,35,32,33,35,34,36,34,35,37,38,39,29,36,30,37,31,38,32,39,
      33,40,37,38,40,39,41,39,40,42,43,44,34,41,35,42,36,43,37,44,38,45,42,43,45,44,46,44,
      45,47,48,49,39,46,40,47,41,48,42,49,43,50,47,48,50,49,51,49,50,52,53,54,44,51,45,52,
      46,53,47,54,48,55,52,52,53,55,54,56,54,55,57,58,59,60,63]

theorem rightPaid : Cost right 64 :=
  single (empty 0) rightTile (by decide +kernel)

end Price
end Accelerando.Utf8.Mosaic
