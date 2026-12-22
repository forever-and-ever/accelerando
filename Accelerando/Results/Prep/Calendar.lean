import Accelerando.ISA.AArch64.Stencil
import Accelerando.Schedule.Refrain
import Accelerando.Schedule.Duel
import Accelerando.Schedule.Clear
import Accelerando.Models.V3.Stores

namespace Accelerando.Prep.Pipeline
open Joint Joint.Scoreboard V3.Conveyor AArch64.Stencil

abbrev Micro := Op Reg

def loadPair : List Micro :=
  [⟨.wide,[x 1],[v 0]⟩,⟨.wide,[x 1],[v 1]⟩]

def produce (r : Nat) : List Micro :=
  [⟨.vector,[v r],[v 2]⟩,⟨.vector,[v r],[v 3]⟩,
   ⟨.spill,[x 0,v 2],[]⟩,⟨.spill,[x 0,v 3],[]⟩]

def chunk := loadPair ++ produce 0 ++ produce 1
def setup : List Micro := [⟨.integer,[],[x 7]⟩]
def step : List Micro := [⟨.integer,[x 1,x 2],[x 1]⟩]
def next : List Micro :=
  [⟨.integer,[x 0],[x 0]⟩,⟨.integer,[x 7],[x 7,flags]⟩,⟨.jump,[flags],[]⟩]
def leave : List Micro := [⟨.jump,[x 30],[]⟩]

def row (test : Bool) := chunk ++ chunk ++ step ++ if test then next else []
def stream (events : List Bool) := setup ++ events.flatMap row ++ leave

/-- One tick buys one 16-byte load, its two widening results six ticks
    later and their paired stores another two ticks later. The two
    overlapping vector demands together exhaust all four pipes. -/
def slot : Route Port :=
  ⟨10,[⟨.decode,0,10⟩,⟨.simdIn,0,5⟩,⟨.readsIn,0,2⟩,⟨.jumpsIn,0,2⟩,
       ⟨.read,0,1⟩,⟨.address,0,1⟩,⟨.result,0,1⟩,⟨.integer,0,3⟩,⟨.branch,1,2⟩,
       ⟨.vector,6,2⟩,⟨.write,8,2⟩,⟨.address,8,2⟩,⟨.vector,8,2⟩]⟩

def rail (a : Nat) : Plan Port := [⟨a,slot⟩]

theorem funded : Rail.Valid rail supply 1 1 where
  positive := by decide
  cycle a := by simp [rail,Slot.delay,Nat.add_comm]
  fixed _ _ := rfl
  fits := by decide +kernel

def seam : File Reg Nat := ⟨0,fun r => if 32 ≤ r.val ∧ r.val < 36 then 7 else 0⟩
def initial (b : Bool) := if b then empty 0 else seam

def chunkTimes (k : Nat) :=
  [k,k+1,k+6,k+6,k+8,k+8,k+7,k+7,k+9,k+9]

def piece (first test last : Bool) : Tile Reg Port :=
  let ops := (if first then setup else []) ++ row test ++ (if last then leave else [])
  let issue := (if first then [0] else []) ++ chunkTimes 0 ++ chunkTimes 2 ++
    [3] ++ (if test then [3,3,4] else []) ++ (if last then [4] else [])
  let front := (if first then [0] else []) ++
    ((List.range 4).flatMap fun i => List.replicate 5 i) ++ List.replicate 5 3
  ops.zipWith (fun op pq => ⟨op.expand,pq.1,pq.2⟩) (front.zip issue)

def rhythm : Refrain Bool Reg Port :=
  ⟨4,setup.map Op.expand,fun test => (row test).map Op.expand,leave.map Op.expand,piece⟩

def Valid (first test last : Bool) :=
  let z := piece first test last
  path z = rhythm.bar first test last ∧
  Scoreboard.check (List.finRange 67) (initial first) (advance 4 4 seam) z ∧
  Voucher rail 0 4 [] [] (plan z) ∧ Dwell 10 z ∧ Done (plan z) 13

instance {a b c : Bool} : Decidable (Valid a b c) := by
  unfold Valid
  dsimp only
  infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem tiles (a b c : Bool) : Valid a b c := by
  revert a b c
  decide +kernel

theorem purchase (a : Nat) (first test last : Bool) :
    Grant rail 10 9 a rhythm.width (initial first) seam
      (stretch a a (rhythm.tile first test last)) (rhythm.bar first test last) := by
  obtain ⟨eq,run,bill,age,done⟩ := tiles first test last
  exact Grant.buy a funded.cycle eq
    ((Scoreboard.checked (names:=List.finRange 67) (by simp)).mp run) bill age done

/-- The schedule does not depend on loop unrolling or the buffer contents. -/
theorem pipeline (a : Nat) {events : List Bool} (live : 0 < events.length) :
    Grant rail 10 9 a (4*events.length) (empty 0) seam
      (rhythm.play a true events) ((stream events).map Op.expand) := by
  have ok := rhythm.sequence (rail:=rail) (seam:=seam) (age:=10) (lag:=9) purchase a _ live
  simpa only [stream,Refrain.song,rhythm,ite_true,List.map_append,List.map_flatMap] using! ok

end Accelerando.Prep.Pipeline
