import Accelerando.Results.Braid.Machine
import Accelerando.Bounds.Tent

namespace Accelerando.Braid
open Joint V3.Conveyor StoreMode
open AArch64.Stencil (Reg)
open Afterglow (next tick lag price)

def code (H i : Nat) (w : List Bool) := (toll H).issue extra (2*i) (trace w)

def block (b slow : Bool) :=
  (toll 0).issue extra (if slow then 2 else 0) (enrich (cell b))

def delayed (i : Nat) (b : Bool) := !b && i != 0

variable (H i : Nat) (b : Bool) (w : List Bool)

theorem cons : trace (b :: w) = enrich (cell b) ++ trace w := by
  simp [trace,image,enrich]

theorem jump :
    (toll H).run (2*i) (enrich (cell b)) = 2*next H i b := by
  cases b
  · change 2*i-1-1 = 2*(i-1)
    omega
  rfl

theorem work : demand Stamped.writes (trace w) = 2*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have unit : demand Stamped.writes (enrich (cell b)) = 2 := by cases b <;> rfl
    rw [cons,demand_append,unit,ih,List.length_cons]
    omega

theorem history : StoreMode.history H (trace w) = 2*lag H w := by
  suffices ∀ i, (toll H).run (2*i) (trace w) = 2*(Afterglow.meter H).run i w from this 0
  induction w with
  | nil => intro i;rfl
  | cons b w ih =>
    intro i
    rw [cons,show (toll H).run (2*i) (enrich (cell b) ++ trace w) =
      (toll H).run ((toll H).run (2*i) (enrich (cell b))) (trace w) from List.foldl_append,jump,ih]
    rfl

theorem script :
    code H i (b::w) = block b (delayed i b) ++ code H (next H i b) w := by
  rw [code,cons,Accountant.issue_append,jump]
  suffices (toll H).issue extra (2*i) (enrich (cell b)) = block b (delayed i b) by
    rw [this];rfl
  cases b
  · cases i with
    | zero => rfl
    | succ i => rw [Nat.mul_succ];rfl
  rfl

theorem bill :
    demand (Scoreboard.fee .write) (code H i w) = 2*(Afterglow.meter H).cost i w := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    have tile : demand (Scoreboard.fee .write) (block b (delayed i b)) = 2*tick i b := by
      cases b <;> cases i <;> rfl
    rw [script,demand_append,tile,ih,Accountant.cost,Nat.mul_add];rfl

theorem charged :
    demand (Scoreboard.fee .write) (StoreMode.lower H (trace w)) = 2*price H w := by
  rw [StoreMode.lower,history];exact bill ..

theorem instructions :
    (image w).length = 2*w.length + w.count false + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [show image (b::w) = cell b ++ image w by simp [image],List.length_append,ih]
    cases b <;> simp [cell] <;> omega

theorem shortest (cheap : (image w).length ≤ 2*w.length+1) :
    w = List.replicate w.length true := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [instructions,List.length_cons] at cheap
    cases b <;> simp at cheap
    · omega
    rw [List.length_cons,List.replicate_succ,← ih (by rw [instructions];omega)]

end Accelerando.Braid
