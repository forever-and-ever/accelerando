import Accelerando.Results.Lathe.Calendar
import Accelerando.Schedule.Embargo
import Accelerando.Schedule.Balance

namespace Accelerando.Lathe
open Joint Joint.Scoreboard Widen X86.AVX2 Zen2.Mill

def play (a : Nat) : Nat → Script
  | 0 => []
  | k+1 => stretch a a (fixed (k == 0)) ++ play (a+4) k

theorem ribbon (m : Mode) (a : Nat) {t : Nat} (positive : 0 < t) :
    Grant rail 8 5 a (4*t) seam (outlet true) (play a t) ((trace (block m) t).map expand) := by
  induction t generalizing a with
  | zero => contradiction
  | succ t ih =>
    rw [play,trace,List.replicate_succ,List.flatten_cons,List.append_assoc,List.map_append]
    cases t with
    | zero =>
      rw [play,List.append_nil]
      simpa only [bar,if_true,List.map_append] using! turn a true m
    | succ k =>
      rw [show 4*(k+1+1) = 4+4*(k+1) by omega]
      have head := turn a false m
      simp only [bar,Bool.false_eq_true,if_false,List.append_nil] at head
      exact head.thenDo (ih _ (by omega))

structure Request where
  slice : Slice
  t : Nat
  fit : Fit slice t
  tick : Nat

namespace Request
variable (r : Request)

def cells := 4*r.t
def path := trace (block r.slice.mode) r.t
def script (a : Nat) := play a r.t
def ticket : Rail.Ticket Port := ⟨r.cells,plan ∘ r.script⟩
def offer := tickets r.path

theorem size : 16 ≤ r.cells := by unfold cells;have := r.fit.trips;omega

theorem grantAt (a : Nat) :
    Grant rail 8 5 a r.cells seam (outlet true) (r.script a) (r.path.map expand) :=
  ribbon _ _ (by have := r.fit.trips;omega)

theorem charged : Rail.Honored rail r.ticket := fun a => (r.grantAt a).paid.cash
theorem valid (a : Nat) : placed .single r.offer (r.ticket.place a) := (r.grantAt a).seats

theorem repeats : Repeats supply r.offer r.cells [r.ticket.place 0] := by
  have paid := Rail.Valid.repeat ticket funded (n:=1) (k:=r.cells) (x:=r)
    (jobs:=r.offer) (by decide) (by have := r.size;omega) r.charged r.valid
    (show 1*r.ticket.count ≤ r.cells*1 by simp [ticket])
  simpa [Rail.placedAt,Rail.number] using paid

end Request

def line : Service.Stage Request Port :=
  ⟨1,5,supply,rail,Request.offer,Request.ticket⟩

theorem equipped : line.Valid where
  positive := by decide
  valid := funded
  charged := Request.charged
  legal := Request.valid
  starts r a := by change Service.From (a/1) _; rw [Nat.div_one]; exact (r.grantAt a).ready
  ends r a := by
    change Done _ ((a + r.cells + 0)/1 + 5)
    rw [Nat.div_one]
    exact (r.grantAt a).done

def deadline (xs : List Request) := line.target Request.tick xs + 5

def Online (xs : List Request) :=
  Batch supply (Request.offer ∘ Prod.snd) line.atSlot (line.bookings Request.tick xs)
    (deadline xs) ∧
  (line.controller Request.tick).follows (Service.Stage.ready Request.tick) xs
    (line.runs Request.tick xs)

theorem causal {xs : List Request} (ordered : Service.Ordered Request.tick xs) : Online xs :=
  ⟨equipped.complete _ _,equipped.follows ordered⟩

end Accelerando.Lathe
