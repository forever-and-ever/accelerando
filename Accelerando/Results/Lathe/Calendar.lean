import Accelerando.Models.Zen2.Mill
import Accelerando.Results.Lathe.Loop

namespace Accelerando.Lathe
open Joint Joint.Scoreboard Widen X86.AVX2 Zen2.Mill

/-- The read and branch cushions at +1 let a real RET cross the seam. -/
def rail (a : Nat) : Plan Port :=
  [⟨a,⟨6,[⟨.front,0,5⟩,⟨.vector,0,4⟩,⟨.bytes,0,32⟩,⟨.arithmetic,0,3⟩,⟨.clear,0,1⟩,
      ⟨.read,0,1⟩,⟨.address,0,1⟩,⟨.branch,1,1⟩,⟨.read,1,1⟩,⟨.address,1,1⟩,
      ⟨.shuffle,4,1⟩,⟨.write,5,1⟩,⟨.address,5,1⟩]⟩⟩]

theorem funded : Rail.Valid rail supply 1 1 where
  positive := by decide
  cycle a := by simp [rail,Slot.delay,Nat.add_comm]
  fixed _ _ := rfl
  fits := by decide +kernel

def seam : Board := ⟨0,fun k => if 17 ≤ k.val ∧ k.val < 21 then 4 else 0⟩

def outlet (last : Bool) : Board := if last then empty 5 else seam

def bar (m : Mode) (last : Bool) := block m ++ if last then ending else []

def main : Mode := ⟨.bh,false⟩

def fixed (last : Bool) : Script :=
  let enter := [0,0,0,0,1,1,1,1,2,2,2,3,3,3]
  let start := [0,1,2,3,5,6,7,8,2,2,2,3,3,4]
  (bar main last).zipWith (fun u x => ⟨expand u,x.1,x.2⟩) (enter.zip start)

theorem shape (m : Mode) : (block m).map expand = (block main).map expand := by
  obtain ⟨size,sign⟩ := m
  cases size <;> cases sign <;> decide +kernel

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem paid (last : Bool) :
    let z := fixed last
    path z = (bar main last).map expand ∧
    Scoreboard.check (List.finRange 34) seam (Scoreboard.advance 4 4 (outlet last)) z ∧
    Voucher rail 0 4 [] [] (plan z) ∧ Dwell 8 z ∧ Done (plan z) 9 := by
  revert last
  decide +kernel

theorem turn (a : Nat) (last : Bool) (m : Mode) :
    Grant rail 8 5 a 4 seam (outlet last) (stretch a a (fixed last)) ((bar m last).map expand) := by
  obtain ⟨path,check,bill,age,done⟩ := paid last
  have eq : (bar m last).map expand = (bar main last).map expand := by
    simp only [bar,List.map_append,shape m]
  rw [eq]
  exact Grant.buy a funded.cycle path
    ((Scoreboard.checked (names:=List.finRange 34) (by simp)).mp check) bill age done

end Accelerando.Lathe
