import Accelerando.Results.Widen.Assemble
import Accelerando.Schedule.Order

namespace Accelerando.Widen
open Joint V3.Conveyor Calendar
open AArch64.Stencil (Reg)

structure Request where
  tick : Nat
  slice : Slice

def work (x : Slice) := (clock Reg).lower (path x.turns x.rest)

def beats (a : Nat) (x : Slice) := script a x.turns x.rest

def ticket (x : Slice) : Rail.Ticket Port :=
  ⟨x.units,fun a => Scoreboard.plan (beats a x)⟩

def line : Service.Stage Request Port :=
  ⟨2,11,supply,rail,work ∘ Request.slice,ticket ∘ Request.slice⟩

theorem paid (x : Slice) : Rail.Honored rail (ticket x) := by
  intro a
  have fits := (verified a x.turns x.rest x.full x.small).pays
  rw [← x.shape] at fits
  exact fits

theorem placedAt (x : Slice) (a : Nat) : placed .single (work x) ((ticket x).place a) := by
  have good := verified a x.turns x.rest x.full x.small
  obtain ⟨_,ok⟩ := good.run
  have done := ok.placed
  rw [good.path] at done
  exact done

theorem valid : line.Valid where
  positive := by decide
  valid := funded
  charged x := paid x.slice
  legal x := placedAt x.slice
  starts x a := (verified a _ _ x.slice.full x.slice.small).begins
  ends x a := by
    have h := (verified a _ _ x.slice.full x.slice.small).time
    rw [← x.slice.shape] at h
    exact h

def train (x : Slice) := [0,x.units].map (ticket x).place

theorem repeats (x : Slice) : Repeats supply (work x) x.units (train x) := by
  have pos : 0 < x.units := Nat.lt_of_lt_of_le (by decide) x.large
  have ok := Rail.Valid.repeat ticket funded (n := 2) (k := x.units) (by decide) pos
    (paid x) (placedAt x) (Nat.le_of_eq (Nat.mul_comm 2 x.units))
  simpa [ticket,train,Rail.placedAt,Rail.number,List.replicate_succ] using ok

def frontier (xs : List Request) := (line.bound Request.tick xs + 1)/2

theorem mixed (xs : List Request) :
    Batch supply (line.jobs ∘ Prod.snd) line.atSlot (line.bookings Request.tick xs)
      (frontier xs + 11) :=
  valid.complete Request.tick xs

theorem causal (xs : List Request) (sorted : Service.Ordered Request.tick xs) :
    (line.controller Request.tick).follows (Service.Stage.ready Request.tick) xs
      (line.runs Request.tick xs) :=
  valid.follows sorted

open Joint.Scoreboard

def timeline (xs : List Request) :=
  (line.bookings Request.tick xs).flatMap fun p => beats p.1 p.2.slice

private theorem tagged (a : Nat) (x : Slice) : Stamped .decode (beats a x) := by
  intro b hb
  have ok := verified a _ _ x.full x.small
  have member : b.op ∈ Scoreboard.path (script a x.turns x.rest) :=
    List.mem_map_of_mem (f := Beat.op) hb
  rw [ok.path] at member
  obtain ⟨⟨f,s,t⟩,_,eq⟩ := List.mem_map.mp member
  simp only [← eq,Op.expand]
  cases f <;> decide +kernel

private theorem silent (i t : Nat) (h : (i+1)/2 ≤ t) :
    Joint.load (footprint .single (rail i)) .decode t = 0 := by
  by_cases carry : i%2 = 1
  · have ne : i/2 ≠ t := by omega
    simp [rail,credit,carry,bus,Calendar.control,footprint,Joint.load,demand,Slot.draws,Workload.phase,ne]
  simp [rail,credit,carry,bus,footprint,Joint.load,demand,Slot.draws,Workload.phase]

theorem ordered (xs : List Request) :
    (timeline xs).Pairwise (fun b c => b.enter+13 ≤ c.enter+13) := by
  have schedule := Service.sequence (X := Request) (w := 2) (charge := line.cost)
    (atTime := Request.tick) (fun i x => beats i x.slice) Beat.enter
  suffices h : (timeline xs).Pairwise (fun b c => b.enter ≤ c.enter) from
    h.imp fun e => Nat.add_le_add_right e _
  apply And.left (schedule ?_ ?_ 0 xs)
  · intro a x
    obtain ⟨t,h⟩ := (verified a _ _ x.slice.full x.slice.small).run
    exact h.retirement 0
  intro a x b hb
  have early := valid.starts x a b.front (List.mem_flatMap.mpr ⟨b,hb,List.mem_cons_self⟩)
  exact ⟨early,admission (tagged a x.slice) (paid x.slice a)
    (emptyAfter (row:=rail) (width:=2) Port.decode silent) b hb⟩

theorem bounded (xs : List Request) :
    Dwell 13 (timeline xs) ∧
    ∀ t, retire 13 t (timeline xs) ≤ 10 ∧ active 13 t (timeline xs) ≤ 130 := by
  have pool := (mixed xs).pooled
  have same : plan (timeline xs) = (line.bookings Request.tick xs).flatMap line.atSlot := by
    simp only [plan,timeline,List.flatMap_assoc]
    rfl
  rw [← same] at pool
  constructor
  · intro b hb
    obtain ⟨pos,_,mem⟩ := List.mem_flatMap.mp hb
    exact (verified _ _ _ pos.2.slice.full pos.2.slice.small).age b mem
  have stamp : Stamped .decode (timeline xs) := by
    intro b hb
    obtain ⟨pos,_,mem⟩ := List.mem_flatMap.mp hb
    exact tagged _ _ b mem
  intro t
  exact queue .decode 10 stamp (fun _ => Nat.le_refl _) pool 13 t

end Accelerando.Widen
