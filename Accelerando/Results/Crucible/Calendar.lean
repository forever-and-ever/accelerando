import Accelerando.Results.Crucible.Rhythm
import Accelerando.Results.Widen.Calendar

namespace Accelerando.Crucible.Rhythm
open Joint Joint.Scoreboard V3.Conveyor
open Widen.Calendar (Script Board control)

/-- Reserve two of the ordinary machine's three read ports. This is
    an allowance for the witness, not a condition on competitors. -/
def reserve (u : Port) (t : Nat) := if u = .read then 2 else supply u t

def link : Route Port :=
  ⟨10,[⟨.read,2,2⟩,⟨.address,2,2⟩,⟨.result,2,2⟩,
    ⟨.write,8,2⟩,⟨.address,8,2⟩,⟨.vector,8,2⟩]⟩

def rail (a : Nat) : Plan Port := [⟨a,control⟩,⟨a,link⟩]

theorem funded : Rail.Valid rail reserve 1 1 where
  positive := by decide
  cycle a := by simp [rail,Slot.delay,Nat.add_comm]
  fixed _ _ := rfl
  fits := by decide +kernel

theorem ceiling (p : Tariff) (t : Nat) :
    Shadow.quote (prices p) (fun u => reserve u t) ≤ p.peak := by
  change 2*p.mint + (2*p.transfer + 0) ≤ 2*(p.mint+p.transfer)
  omega

def dots (first test last : Bool) :=
  (if first then [0,0,0,0,0,0,0,1,1] else []) ++
  ((List.range 4).flatMap fun j => [2+j,2+j,8+j,8+j]) ++
  [3] ++ (if test then [3,3,4] else []) ++ (if last then [3] else [])

def fixed (first test last : Bool) : Script :=
  let front := [if first then 10 else 1,5,5,10].zipIdx.flatMap fun (n,i) => List.replicate n i
  (bar first test last).zipWith (fun u x => ⟨u.op.expand,x.1,x.2⟩)
    (front.zip (dots first test last))

def sheet (xs : Path) := (xs.map V3.Conveyor.Stamped.op).map Op.expand

def seam : Board := ⟨0,fun i => if 32 ≤ i.val ∧ i.val < 40 then 7 else 2⟩

def start (first : Bool) := if first then empty (K:=AArch64.Stencil.Reg) 0 else seam

def Stamp (s : Board) (z : Script) (xs : Path) :=
  path z = sheet xs ∧ Scoreboard.check (List.finRange 67) s (Scoreboard.advance 4 4 seam) z ∧
    Voucher rail 0 4 [] [] (plan z) ∧ Dwell 11 z ∧ Done (plan z) 13

instance {s : Board} {z : Script} {xs : Path} : Decidable (Stamp s z xs) := by
  unfold Stamp
  infer_instance

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem stamps (a b c : Bool) : Stamp (start a) (fixed a b c) (bar a b c) := by
  revert a b c
  decide +kernel

end Accelerando.Crucible.Rhythm
