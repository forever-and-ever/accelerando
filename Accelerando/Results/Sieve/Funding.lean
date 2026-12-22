import Accelerando.Models.V3.Conveyor
import Accelerando.Schedule.Balance

namespace Accelerando.Sieve.Funding
open Joint V3.Conveyor

/-- Six independent progress counters. Dispatch can run ahead of
    execution, and a fixed opening cost need not recur with the loop. -/
structure Cut where
  delivered : Nat
  sectors : Nat
  turns : Nat
  opening : Nat
  masks : Nat
  ending : Nat

def start (a : Nat) : Cut := ⟨a/3,a,a/3,a/3,a/3,a/3⟩

def middle (a f k : Nat) : Cut :=
  ⟨a/3+f,a+8+12*k,a/3+4*k,a/3+13,a/3+2,a/3⟩

def bit (n t : Nat) := if t < n then 1 else 0

def dispatch (n : Nat) (u : Port) (t : Nat) :=
  match u with
  | .decode | .readsIn | .jumpsIn | .simdIn => if t < n then rate u else 0
  | _ => 0

/-- All three positions pay for a read, but only position zero
    contributes pair capacity and the fourth load result. -/
def bus (n : Nat) (u : Port) (t : Nat) :=
  if t < 15 then 0 else
  let position := (t-15)*3
  let seats := min 3 (n-position)
  let extra := bit n position
  match u with
  | .read | .address => seats
  | .pair => extra
  | .result => seats + extra
  | _ => 0

def wheel (n : Nat) : Supply Port
  | .integer, t => bit (n+10) t + bit (n+23) t + bit (n+24) t
  | .vector, t => 2 * bit (n+26) t
  | .branch, t => bit (n+12) t
  | _, _ => 0

def edge (a p e : Nat) : Supply Port
  | .integer, t => bit a t + bit (e+12) t + bit (e+49) t
  | .vector, t => 2 * bit (e+46) t
  | .branch, t => bit (e+13) t + bit (e+50) t
  | .predicate, t => bit (p+11) t
  | _, _ => 0

def Cut.balance (x : Cut) : Supply Port := fun u t =>
  dispatch x.delivered u t + bus x.sectors u t + wheel x.turns u t +
    edge x.opening x.masks x.ending u t

def fund (a : Nat) := (start a).balance

def coupon (u : Port) (t : Nat) (n : Nat := 1) : Draw Port := ⟨u,t,n⟩

def regular : List (Draw Port) := [
  coupon .decode 0 10,coupon .readsIn 0 6,coupon .jumpsIn 0 4,coupon .simdIn 0 5,
  coupon .integer 10,coupon .integer 23,coupon .integer 24,coupon .vector 26 2,
  coupon .branch 12,coupon .integer 0,coupon .integer 12,coupon .integer 49,
  coupon .vector 46 2,coupon .branch 13,coupon .branch 50,coupon .predicate 11]

def row (a : Nat) : Plan Port :=
  [⟨a/3,⟨51,[coupon .read 15,coupon .address 15,coupon .result 15] ++
    (if a%3 = 0 then [coupon .result 15,coupon .pair 15] else []) ++
    (if a%3 = 2 then regular else [])⟩⟩]

theorem funded : Rail.Valid row supply 3 1 where
  positive := by decide
  cycle p := by
    simp only [row,show (p+3)/3 = p/3+1 by omega,show (p+3)%3 = p%3 by omega,
      Slot.delay,List.map_cons,List.map_nil,Nat.add_comm 1]
  fixed _ _ := rfl
  fits := by decide +kernel

private theorem seat (a t : Nat) :
    min 3 (a-(t-15)*3) + (if a/3+15=t then 1 else 0) =
    min 3 (a+1-(t-15)*3) ∨ t < 15 := by
  split <;> omega

private theorem arrive (a t n : Nat) :
    (if t < a then n else 0) + (if a=t then n else 0) =
      if t < a+1 then n else 0 := by
  split <;> split <;> split <;> omega

set_option maxHeartbeats 3600000 in
theorem deposit (a : Nat) (r : Port) (t : Nat) :
    fund a r t + Pays.invoice (row a) r t = fund (a+1) r t := by
  have seated : (if t < 15 then 0 else min 3 (a-(t-15)*3)) + (if a/3+15=t then 1 else 0)
      = (if t < 15 then 0 else min 3 (a+1-(t-15)*3)) := by
    split
    · split <;> omega
    next h => exact (seat _ _).resolve_right h
  have extra : (if t < 15 then 0 else bit a ((t-15)*3)) +
      (if a%3=0 then if a/3+15=t then 1 else 0 else 0) =
      (if t < 15 then 0 else bit (a+1) ((t-15)*3)) := by
    unfold bit
    repeat' first | omega | split
  have both (n : Nat) : (if t < 15 then 0 else min 3 (n-(t-15)*3) + bit n ((t-15)*3)) =
      (if t < 15 then 0 else min 3 (n-(t-15)*3)) + (if t < 15 then 0 else bit n ((t-15)*3)) := by
    split <;> simp
  by_cases h : a%3=2
  · have more : (a+1)/3 = a/3+1 := by omega
    rw [if_neg (show a%3 ≠ 0 by omega)] at extra
    have tick (n c : Nat) :
        (if t < a/3+n then c else 0) + (if a/3+n=t then c else 0) =
        if t < a/3+(n+1) then c else 0 := by rw [← Nat.add_assoc,arrive]
    have atZero (c : Nat) := arrive (a/3) t c
    have c10 := tick 10 1
    have c11 := tick 11 1
    have c12 := tick 12 1
    have c13 := tick 13 1
    have c23 := tick 23 1
    have c24 := tick 24 1
    have c26 := tick 26 2
    have c46 := tick 46 2
    have c49 := tick 49 1
    have c50 := tick 50 1
    have zero := atZero 1
    have product (n : Nat) : 2 * bit n t = if t<n then 2 else 0 := by unfold bit; split <;> decide
    cases r <;>
      simp [fund,start,Cut.balance,Pays.invoice,row,footprint,h,Slot.draws,Workload.phase,
        load,demand,coupon,regular,more,dispatch,rate,bus,wheel,edge,
        product,Nat.add_assoc] <;> first | exact atZero _ | skip
    all_goals
      simp only [bit,Nat.reduceAdd] at *
      try simp only [both]
      omega
  have same : (a+1)/3 = a/3 := by omega
  by_cases eq : a%3=0 <;> simp only [eq,ite_true,ite_false] at extra <;>
    simp [fund,start,Cut.balance,Pays.invoice,row,footprint,h,eq,Slot.draws,Workload.phase,
      load,demand,coupon,same] <;>
    cases r <;> simp [bus,both] <;> omega

end Accelerando.Sieve.Funding
