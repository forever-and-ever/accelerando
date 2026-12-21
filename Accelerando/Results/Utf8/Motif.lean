import Accelerando.Models.Zen2.Weir
import Accelerando.Results.Utf8.Machine
import Accelerando.Schedule.Pattern

namespace Accelerando.Utf8.Motif
open Joint Joint.Scoreboard Zen2 Zen2.Weir
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem inspect {period pad : Nat} {s : Board} {xs : Tape} {z : Weir.Tile}
    {log : Station.Record Nat}
    (ok : 0 < period ∧ s.door ≤ pad ∧ (∀ r : Reg, s.atName r ≤ pad) ∧
      Station.Receipt xs z log ∧
      Scoreboard.check (List.finRange 34) s (Scoreboard.advance period period s) z ∧
      Dwell 15 z ∧ Fits supply (footprint (.periodic period) (plan z)) ∧
      Cadence.Immediate (plan z) ∧ Done (plan z) (period+pad)) :
    Station.Receipt xs z log ∧ Pattern supply 15 period pad s z := by
  obtain ⟨pos,door,regs,ops,run,age,paid,inst,done⟩ := ok
  exact ⟨ops,pos,fun _ _ => rfl,⟨door,regs⟩,
    (Scoreboard.checked (names:=List.finRange 34) (by simp)).mp run,age,paid,inst,done⟩

def fetch (i t : Nat) : Station.Record Nat := [(.request i,t)]

def first : Station.Record Nat :=
  [(.demand [0],3),(.demand [0],7),(.demand [0],7),
   (.demand [0],8),(.demand [0],8),(.demand [0],9)]

def next (i j : Nat) : Station.Record Nat :=
  [(.demand [i-1,i],0),(.demand [i],4),(.demand [i-1,i],1),(.demand [i-1,i],2),
   (.demand [i-1,i],3),(.request j,2),(.demand [i],4),(.demand [i],5),
   (.demand [i],5),(.demand [i],6),(.demand [i],6)]

def finish (i : Nat) : Station.Record Nat := [(.demand [i],0)]

def entry := tape 0 (code (Text.entry ++ [Text.direct,Text.size,Text.skip] ++ Text.seed))

def entryTile := Station.tile entry <|
  [0,0,0,0,0,1,1,1].zip
    [0,0,0,1,0,2,1,1]

theorem entryPaid :
    Station.Receipt entry entryTile [] ∧
    Pattern supply 15 4 0 (empty 0) entryTile :=
  inspect (by decide +kernel)

def hint := tape 0 (fire 0)

def hintTile := Station.tile hint <|
  [0,0,0,0].zip
    [0,0,1,2]

theorem hintPaid :
    Station.Receipt hint hintTile (fetch 0 0) ∧
    Pattern supply 15 1 2 ⟨0,fun r => if r = cc then 1 else 0⟩ hintTile :=
  inspect (by decide +kernel)

def opening := tape 0 (header 0)

def openingTile := Station.tile opening <|
  [0,0,0,0,1,1,1,1,2,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,
     6,6,6,6,7,7,7,7,7,7,7,8,8,8,8,8,8,9,9,9,9,10,10,10,10,
     11,11,11].zip
    [0,0,0,1,1,2,2,3,2,3,8,11,11,12,12,8,12,13,12,9,13,14,14,10,14,
     15,15,16,17,18,7,13,7,13,8,15,8,15,9,14,16,16,17,17,18,16,19,17,20,21,
     22,11,11]

theorem openingPaid :
    Station.Receipt opening openingTile first ∧
    Pattern supply 15 24 0 (empty 0) openingTile :=
  inspect (by decide +kernel)

def turn := tape 0 (roundLog 64 8192)

def turnTile := Station.tile turn <|
  [0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,
     4,4,4,4,4,4,4,4,4,5,5,5,5,5,5,6,6,6,6,6,7,7,7,7,7].zip
    [0,7,4,9,1,8,2,9,0,3,10,10,8,9,1,12,11,12,12,2,13,13,14,15,3,
     4,11,5,10,5,14,6,15,4,6,14,11,12,13,5,15,13,16,14,6,17,16,18,19,7]

private def seam : Board :=
  ⟨0,fun r => if (17 ≤ r.val ∧ r.val ≤ 24) ∨ r.val = 33 then 12 else 0⟩

theorem turnPaid :
    Station.Receipt turn turnTile (next 1 65) ∧
    Pattern supply 15 8 12 seam turnTile :=
  inspect (by decide +kernel)

def exit := tape 0 (ending 0)

def exitTile := Station.tile exit <|
  [0,0,0,0,0,0,1,1].zip
    [0,0,5,6,7,10,7,11]

theorem exitPaid :
    Station.Receipt exit exitTile (finish 0) ∧
    Pattern supply 15 16 0 (empty 0) exitTile :=
  inspect (by decide +kernel)

def run (q : Nat) :=
  reel entryTile 4 0 1 ++ reel hintTile 1 4 65 ++ reel openingTile 24 80 1 ++
    reel turnTile 8 104 (q-1) ++ reel exitTile 16 (108+q*8) 1

theorem packed (q : Nat) (large : 1 ≤ q) :
    Strip supply 15 0 (128+q*8) (run q) := by
  have extend {a b c : Nat} {z : Weir.Tile} (ok : Strip supply 15 a b z) (le : b ≤ c) :
      Strip supply 15 a c z :=
    {ok with
      order := ok.order.loosen ⟨le,fun _ => le⟩
      drain := fun v mem => Nat.le_trans (ok.drain v mem) le}
  have initial := entryPaid.2.wind 0 1
  have warm := extend (hintPaid.2.wind 4 65) (c:=80) (by decide)
  have head := openingPaid.2.wind 80 1
  have body := turnPaid.2.wind 104 (q-1)
  rw [show 104+(q-1)*8+12 = 108+q*8 by omega] at body
  have last := extend (exitPaid.2.wind (108+q*8) 1) (c:=128+q*8) (by omega)
  exact ((((initial.append warm (by decide)).append head (by decide)).append body (by omega)).append
    last (by omega))

end Accelerando.Utf8.Motif
