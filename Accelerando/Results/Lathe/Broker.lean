import Accelerando.Results.Lathe.Clang
import Accelerando.Models.Zen2.Mill
import Accelerando.Schedule.Debit

namespace Accelerando.Lathe.Clang
open Joint Joint.Scoreboard Widen X86.AVX2 Zen2.Mill

inductive Phase where
  | open | close | solo
  deriving DecidableEq, Repr

def Phase.shared : Phase → Bool
  | .solo => false
  | _ => true

def Phase.next : Phase → Phase
  | .open => .close
  | .close => .open
  | .solo => .solo

def Phase.carry (p : Phase) := (p == .close).toNat

/-- A read slot at +1, an indexed store slot at +6. Each requires
    a load-capable address port. Both can pay a stack read.
    Isolating indexed stores leaves a spare load-capable port. -/
def allowance (shared : Bool) (i : Nat) : Plan Port :=
  [⟨i,⟨7,[⟨.front,0,5⟩,⟨.vector,0,4⟩,⟨.bytes,0,32⟩,⟨.arithmetic,0,3⟩,⟨.clear,0,1⟩,
      ⟨.read,1,1⟩,⟨.address,1,1⟩,⟨.branch,3,1⟩,⟨.address,2,1⟩,⟨.shuffle,5,1⟩,
      ⟨.read,if shared then 6 else 2,1⟩,⟨.write,6,1⟩,⟨.address,6,1⟩]⟩⟩]

abbrev rail := allowance true

theorem funded (shared : Bool) : Rail.Valid (allowance shared) supply 1 1 where
  positive := by decide
  cycle a := by simp [allowance,Slot.delay,Nat.add_comm]
  fixed _ _ := rfl
  fits := by cases shared <;> decide +kernel

def seam : Board := ⟨0,fun i => if 17 ≤ i.val ∧ i.val < 21 then 5 else 0⟩
def output (last : Bool) : Board := if last then empty 11 else seam

def text (m : Mode) (first last : Bool) :=
  (if first then start else []) ++ group m ++ if last then ending else []

def main : Mode := ⟨.bh,false⟩

def fixed (p : Phase) (first last : Bool) : Script :=
  let d := p.carry
  let enter := (if first then [0,0] else []) ++ [0,0,1,1,1,1,2,2,2,2,2,3,3]
  let issue := (if first then [0,0] else []) ++
    [1,2,3,4,6+d,7+d,8+d,9+d,2,3,4,3,if p == .open then 10 else 5]
  (text main first last).zipWith (fun i h => ⟨project p.shared i,h.1,h.2⟩) (enter.zip issue)

def note (first : Bool) (a : Nat) : Plan Port :=
  [⟨a+6,if first then (expand .ret).execute else (expand (.indexedWrite 0 2 0)).execute⟩]

def debt (p : Phase) (first : Bool) (a : Nat) : Plan Port :=
  if p == .close then note first a else []

def borrow (p : Phase) (last : Bool) (a : Nat) : Plan Port :=
  if last then debt p.next true (a+4) else debt p false (a+4)

def cost (p : Phase) (last : Bool) := 4 + if last then p.carry else 0

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem shape (m : Mode) (b : Bool) :
    (group m).map (project b) = (group main).map (project b) := by
  obtain ⟨size,sign⟩ := m
  cases size <;> cases sign <;> cases b <;> decide +kernel

theorem paid (p : Phase) (f l : Bool) :
    let z := fixed p f l
    let n := cost p l
    path z = (text main f l).map (project p.shared) ∧
    Scoreboard.check (List.finRange 34) seam (Scoreboard.advance n n (output l)) z ∧
    Voucher (allowance p.shared) 0 n (borrow p l 0) (debt p f 0) (plan z) ∧
    Dwell 12 z ∧ Done (plan z) (n+11) := by
  revert f l
  cases p <;> decide +kernel

theorem buy (a : Nat) (p : Phase) (f l : Bool) (m : Mode) :
    Grant (allowance p.shared) 12 11 a (cost p l) seam (output l) (stretch a a (fixed p f l))
      ((text m f l).map (project p.shared)) (debt p f a) (borrow p l a) := by
  obtain ⟨path,check,bill,age,done⟩ := paid p f l
  have eq : (text m f l).map (project p.shared) = (text main f l).map (project p.shared) := by
    simp only [text,List.map_append,shape m]
  have late (p : Phase) (f : Bool) (n : Nat) :
      (debt p f n).map (Slot.delay a) = debt p f (a+n) := by
    cases p <;> simp [debt,note,Slot.delay,Nat.add_assoc]
  have extra : (borrow p l 0).map (Slot.delay a) = borrow p l a := by
    cases l <;> exact late _ _ 4
  rw [eq]
  have ok := Grant.buy a (funded _).cycle path
    ((Scoreboard.checked (names:=List.finRange 34) (by simp)).mp check) bill age done
  rw [extra,late,Nat.add_zero] at ok
  exact ok

end Accelerando.Lathe.Clang
