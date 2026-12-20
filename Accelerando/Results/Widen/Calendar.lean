import Accelerando.Results.Widen.Kernel
import Accelerando.Schedule.Voucher

namespace Accelerando.Widen.Calendar
open Joint Joint.Scoreboard V3.Conveyor
open AArch64.Extend (Insn)
open AArch64.Stencil (Reg)

abbrev Script := Tile Reg Port
abbrev Board := File Reg Nat

def control : Route Port :=
  ⟨2, [⟨.decode,0,10⟩,⟨.readsIn,0,6⟩,⟨.jumpsIn,0,4⟩,⟨.simdIn,0,5⟩,
    ⟨.integer,0,6⟩,⟨.predicate,0,1⟩,⟨.branch,1,3⟩]⟩

def bus : Route Port :=
  ⟨12, [⟨.read,4,1⟩,⟨.address,4,1⟩,⟨.result,4,1⟩,
        ⟨.write,10,1⟩,⟨.address,10,1⟩,⟨.vector,10,1⟩]⟩

def credit (p t : Nat) : Plan Port := if p = 1 then [⟨t,control⟩] else []

def rail (a : Nat) : Plan Port := ⟨a/2,bus⟩ :: credit (a%2) (a/2)

theorem funded : Rail.Valid rail supply 2 1 where
  positive := by decide
  cycle a := by
    simp only [rail,show (a+2)/2 = 1+a/2 by omega,show (a+2)%2 = a%2 by omega,
      credit,List.map_cons,Slot.delay]
    split <;> rfl
  fixed _ _ := rfl
  fits := by decide +kernel

def stamp (code : List Insn) (counts issues : List Nat) : Script :=
  let front := counts.zipIdx.flatMap fun (n,i) => List.replicate n i
  (price code).zipWith (fun op x => ⟨op.expand,x.1,x.2⟩) (front.zip issues)

def readAt (p i : Nat) := 4 + (p+i)/2

def duo (p i : Nat) :=
  let x := readAt p (1+i)
  let y := readAt p (2+i)
  [x,y,x+6,y+6]

def spine (p i t : Nat) :=
  ((List.range 4).flatMap fun j => duo p (8*i+2*j)) ++ [t,t,t,t+1]

def before (m : Mode) (k : Nat) := entry m ++ (List.replicate k (turn m)).flatten

def opening (p : Nat) :=
  stamp (before canonical 3) [10,9,7,5,5,9,5,5,9,5,5,7]
    ([0,0,1,2,0,4,10,2,2,2,3,2,2,2,3,3,3,3,4,5,6] ++
      spine p 0 5 ++ spine p 1 8 ++ spine p 2 11)

def lap (p : Nat) := stamp (turn canonical) [4,4,4,8] (spine p 0 3)

def closing (p r : Nat) :=
  let a := r/4*2
  let b := r/2
  let endRow := if r%2 = 0 then 4 else 8
  let counts := match b with
    | 0 => [endRow+2]
    | 1 => [8,endRow]
    | 2 => [5,6,endRow+1]
    | _ => [5,6,7,endRow]
  let odd := readAt p (1+2*b)
  let last := readAt p (1+r)
  stamp (exit canonical r) counts
    ([0] ++ (if picked r 2 then duo p 0 ++ duo p 2 ++ [1,1] else []) ++
     [a] ++ (if picked r 1 then duo p (2*a) ++ [a,a] else []) ++
     [max 1 b] ++ (if picked r 0 then [odd,odd+6,b,b] else []) ++
     [last,last+6,max 1 b])

def seam : Board := ⟨0,fun i => if 32 ≤ i.val ∧ i.val < 40 then 10 else 0⟩

def Assert (z : Script) (code : List Insn) (s t : Board) (d : Nat) :=
  Scoreboard.path z = (price code).map Op.expand ∧
  Scoreboard.check (List.finRange 67) s t z ∧ Dwell 13 z ∧ Done (plan z) d

instance {z : Script} {code : List Insn} {s t : Board} {d : Nat} :
    Decidable (Assert z code s t d) := by unfold Assert; infer_instance

/-- Two spare branch slots at the lap boundary, plus one unspent
    dispatch bundle when the stream started in the second lane. -/
def carry (p t : Nat) : Plan Port := ⟨t,⟨1,[⟨.branch,0,2⟩]⟩⟩ :: credit p t

def start (p : Nat) :=
  Assert (opening p) (before canonical 3) (empty 0) (advance 12 12 seam) 24 ∧
  Voucher rail p 25 [] (carry p 12) (plan (opening p))

def run (p : Nat) :=
  Assert (lap p) (turn canonical) seam (advance 4 4 seam) 16 ∧
  Voucher rail (p+1) 8 (carry p 0) (carry p 4) (plan (lap p))

def finish (p r : Nat) :=
  Assert (closing p r) (exit canonical r) seam (empty 24) ((p+r+3)/2+11) ∧
  Voucher rail (p+1) (r+1) (carry p 0) [] (plan (closing p r))

instance {p : Nat} : Decidable (start p) := by unfold start; infer_instance
instance {p : Nat} : Decidable (run p) := by unfold run; infer_instance
instance {p r : Nat} : Decidable (finish p r) := by unfold finish; infer_instance

end Accelerando.Widen.Calendar
