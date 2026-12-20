import Accelerando.Results.Sieve.Windows
import Accelerando.Results.Sieve.Kernel

namespace Accelerando.Sieve.Calendar
open Joint Joint.Scoreboard V3.Conveyor
open AArch64.Stencil (Insn Reg)

abbrev Script := Tile Reg Port
abbrev Board := File Reg Nat

def expand (code : List Insn) := (code.map Insn.op).map Op.expand

/-- A schedule suggestion can be malformed. The certificate compares
    the complete price path after zipping, including the return. -/
def stamp (front : List Nat) (issues : List Nat) (code : List Insn) : Script :=
  let times := front.zipIdx.flatMap fun (n,t) => List.replicate n t
  (expand code).zipWith (fun op x => ⟨op,x.1,x.2⟩) (times.zip issues)

def load (p i : Nat) := 15 + (p+i)/3

def init (p : Nat) : Script :=
  stamp [10,7,6]
    ([0,1,2,3,4,5,8,9,6,10,11,load p 0,12,load p 1] ++
      (List.range 6).map (fun i => load p (2+i)) ++ [11,12,7]) entry

def lap (p : Nat) :=
  ((List.range 4).flatMap fun i =>
    [(load p (8+3*i)),load p (9+3*i),load p (10+3*i),
     23+i,24+i,26+i,26+i]) ++ [10,11,12]

def single (p : Nat) := stamp [8,10,9,4] (lap p) turn

/-- A double tile buys eight ticks of issue for seven of dispatch. -/
def double (p : Nat) :=
  stamp [8,10,9,10,8,8,9] (lap p ++ (lap p).map (4+·)) (turn++turn)

def exitRows : Nat → List Nat
  | 0 => [10,9]
  | 1 => [10,5,6]
  | 2 => [10,7,7]
  | 3 => [10,7,9]
  | 4 => [8,10,6,4]
  | 5 => [8,10,5,7]
  | 6 => [8,7,9,9]
  | 7 => [8,7,9,5,6]
  | 8 => [7,5,5,10,9]
  | 9 => [7,5,5,10,5,6]
  | 10 => [7,5,5,10,7,7]
  | _ => [7,5,5,10,7,9]

def groupTime (p base gate i n : Nat) :=
  let lanes := (List.range n).map (i+·)
  lanes.map (fun j => load p (8+base+j)) ++ lanes.reverse.map (fun j => gate+j/2)

def rest (p r : Nat) : Script :=
  let segment := fun i t xs => t :: if (r / 2^i)%2 == 1 then xs else []
  let a := groupTime p 0 28
  let b := groupTime p (r/8*8) 32
  let c := groupTime p (r/4*4) 34
  let d := groupTime p (r/2*2) 36
  stamp (exitRows r)
    ([8] ++ segment 3 9 (a 0 3 ++ a 3 3 ++ a 6 2 ++ [10]) ++
      segment 2 10 (b 0 3 ++ b 3 1 ++ [11]) ++ segment 1 11 (c 0 2 ++ [12]) ++
      segment 0 12 (d 0 1) ++ [28,29,38,38,39,39,40,41,43,12,45,47,48,49])
    (ending r)

/-- Only X1, X2, X3, X5 and V0–V7 are loop-carried.
    Other names may be conservatively late. -/
def ready (r : Reg) :=
  if r.val = 1 then 8 else if r.val = 5 then 10 else
  if r.val = 2 ∨ r.val = 3 then 24 else
  if 32 ≤ r.val ∧ r.val < 40 then 25 + (r.val-32)/2 else 32

def boundary : Board := ⟨0,ready⟩

def exitBoard : Board := ⟨6,fun _ => 50⟩

def Audit (z : Script) (code : List Insn) (s t : Board)
    (w k d : Nat) (cost : Supply Port) : Prop :=
  Scoreboard.path z = expand code ∧
  Scoreboard.check (List.finRange 67) s t z ∧ Gap z k ∧ Done (plan z) d ∧
  Fits (Funding.dispatch w) (footprint .single (deliver z)) ∧
  Fits cost (footprint .single (execute z))

instance {z : Script} {code : List Insn} {s t : Board} {w k d : Nat} {cost : Supply Port} :
    Decidable (Audit z code s t w k d cost) := by unfold Audit; infer_instance

abbrev entrance (p : Nat) :=
  Audit (init p) entry (empty 0) (advance 3 0 boundary) 3 0 24 (Funding.opening p)

abbrev spacious (p : Nat) :=
  Audit (single p) turn boundary (advance 4 4 boundary) 4 3 32 (Funding.stride p 1)

abbrev compressed (p : Nat) :=
  Audit (double p) (turn++turn) boundary (advance 7 8 boundary) 7 3 36 (Funding.stride p 2)

abbrev finish (p r : Nat) :=
  Audit (rest p r) (ending r) boundary exitBoard 6 0 50 (Funding.closing p r)

end Accelerando.Sieve.Calendar
