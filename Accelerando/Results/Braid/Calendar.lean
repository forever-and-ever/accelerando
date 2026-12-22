import Accelerando.Results.Braid.Pulse
import Accelerando.Schedule.Grant

namespace Accelerando.Braid
open Joint Joint.Scoreboard V3.Conveyor
open AArch64.Stencil (Reg)
open Afterglow (next tick lag price)

def rail (a : Nat) : Plan Port :=
  [⟨a,⟨1,[⟨.write,0,2⟩,⟨.address,0,2⟩,⟨.vector,0,2⟩,⟨.integer,0,1⟩,
    ⟨.branch,0,1⟩,⟨.decode,0,4⟩,⟨.simdIn,0,2⟩,⟨.jumpsIn,0,1⟩]⟩⟩]

theorem funded : Rail.Valid rail supply 1 1 where
  positive := by decide
  cycle a := by simp [rail,Slot.delay,Nat.add_comm]
  fixed _ _ := rfl
  fits := by decide +kernel

def exit := code 0 0 []

def select (b slow last : Bool) := block b slow ++ (if last then exit else [])

def tile (b slow last : Bool) : Tile Reg Port :=
  (select b slow last).zipWith (fun x t => ⟨x,0,t⟩) [0,if slow then 1 else 0,0,0]

def Stamp (z : Tile Reg Port) (ops : List (Instruction Reg Port)) (t : Nat) :=
  path z = ops ∧ check (List.finRange 67) (empty 0) (advance t t (empty 0)) z ∧
    Voucher rail 0 t [] [] (plan z) ∧ Dwell 3 z ∧ Done (plan z) (t+1)

instance {z : Tile Reg Port} {ops : List (Instruction Reg Port)} {t : Nat} :
    Decidable (Stamp z ops t) := by unfold Stamp;infer_instance

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem stamps (i : Nat) (b last : Bool) :
    Stamp (tile b (delayed i b) last) (select b (delayed i b) last) (tick i b) := by
  cases i with
  | zero => revert b last;decide +kernel
  | succ i =>
    simp [delayed,tick]
    revert b last;decide +kernel

abbrev Placed (a d : Nat) (z : Tile Reg Port) (ops : List (Instruction Reg Port)) :=
  Grant rail 3 1 a d (empty 0) (empty 0) z ops

theorem lift (a i : Nat) (b last : Bool) :
    Placed a (tick i b) (stretch a a (tile b (delayed i b) last)) (select b (delayed i b) last) := by
  obtain ⟨path,check,bill,age,time⟩ := stamps i b last
  exact Grant.buy a funded.cycle path
    ((Scoreboard.checked (names:=List.finRange 67) (by simp)).mp check) bill age time

def play (H a i : Nat) : List Bool → Tile Reg Port
  | [] => []
  | b::w => stretch a a (tile b (delayed i b) w.isEmpty) ++ play H (a+tick i b) (next H i b) w

theorem composed (H a i : Nat) (b : Bool) (w : List Bool) :
    Placed a ((Afterglow.meter H).cost i (b::w)) (play H a i (b::w)) (code H i (b::w)) := by
  induction w generalizing a i b with
  | nil =>
    rw [play,play,List.append_nil,script]
    exact lift a i b true
  | cons x xs ih =>
    rw [play,script]
    have eq := (lift a i b false).thenDo (ih (a+tick i b) (next H i b) x)
    rw [select,if_neg (by decide),List.append_nil] at eq
    exact eq

def ticket (H : Nat) (w : List Bool) : Rail.Ticket Port :=
  ⟨price H w,fun a => plan (play H a (lag H w) w)⟩

theorem repeats (H : Nat) {w : List Bool} (live : 0 < w.length) :
    Repeats supply ((StoreMode.clock H Reg).lower (trace w)) (price H w)
      [(ticket H w).place 0] := by
  have pos := Nat.lt_of_lt_of_le live (Afterglow.minimum H (lag H w) w)
  have fits (a : Nat) : Placed a (price H w) (play H a (lag H w) w) (code H (lag H w) w) := by
    cases w with
    | nil => contradiction
    | cons b w => exact composed ..
  have ok := Rail.Valid.repeat (ticket H) funded (n:=1) (k:=price H w) (x:=w)
    (jobs:=jobs (code H (lag H w) w)) (by decide) pos
    (fun a => (fits a).paid.cash) (fun a => (fits a).seats)
    (show 1*(ticket H w).count ≤ price H w*1 by simp [ticket])
  change Repeats supply (jobs (StoreMode.lower H (trace w))) _ _
  rw [StoreMode.lower,history]
  simpa [Rail.placedAt,Rail.number,code] using ok

end Accelerando.Braid
