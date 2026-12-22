import Accelerando.Results.Falx.Calendar

namespace Accelerando.Falx
open Joint Joint.Scoreboard V3.Conveyor
open AArch64.Scalable
open Widen (Mode Slice)
open Crucible.Rhythm (rail funded)

def turns (k t : Nat) := 4*(t*2^k)
def cost (k t d : Nat) := d*turns k t

set_option maxHeartbeats 1600000 in
theorem volume (m : Mode) (k t : Nat) :
    demand (fee .write) (expand (trace m k t)) = turns k t * 2 := by
  let count := fun xs => demand (fee .write) (expand xs)
  have plus (a b) : count (a++b) = count a + count b := by
    simp only [count,append,demand_append]
  have rowCost : count (row m) = 8 := by
    change demand (fee .write) (expand (row Widen.canonical)) = 8
    decide +kernel
  have block (n : Nat) : count (sweep m n) = 8*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold sweep at *
      rw [List.replicate_succ,List.flatten_cons,plus,ih,rowCost]
      omega
  have bill : count (lap m k) = 8*2^k := by
    rw [lap,plus,block,show count [.sub,back k] = 0 from rfl,Nat.add_zero]
  have all : count (List.replicate t (lap m k)).flatten = t*(8*2^k) := by
    induction t with
    | zero => rw [Nat.zero_mul];rfl
    | succ t ih =>
      rw [List.replicate_succ,List.flatten_cons,plus,ih,bill,Nat.succ_mul t,Nat.add_comm]
  have free : count (setup m k) = 0 := by rw [setup];split <;> rfl
  change count (trace m k t) = _
  rw [trace,plus,plus,free,all,show count [.ret] = 0 from rfl,turns,
    Nat.zero_add,Nat.add_zero,Nat.mul_left_comm]
  omega

theorem base (m : Mode) (k t : Nat) (trips : 0 < t) :
    Saturated supply .write 2 (turns k t) (beats 0 k t) (expand (trace m k t)) := by
  have stamp := checked m 0 k t trips
  refine ⟨stamp.path,⟨_,stamp.order⟩,?_,fun _ => Nat.le_refl _,by decide,volume ..⟩
  let book := fun (_ : Unit) => Rail.Ticket.mk (turns k t) (fun a => plan (beats a k t))
  have pos : 0 < turns k t := Nat.mul_pos (by decide) (Nat.mul_pos trips (Nat.pow_pos (by decide)))
  have paid : Rail.Valid rail supply 1 1 := ⟨funded.positive,funded.cycle,fun _ _ => rfl,by decide +kernel⟩
  have ok := Rail.Valid.repeat book paid (n:=1) (x:=()) (by decide) pos
    (jobs:=jobs (expand (trace m k t))) (fun a => (checked m a k t trips).paid.cash)
    (fun a => (checked m a k t trips).seats) (by simp [book])
  simpa [Rail.placedAt,Rail.number,book] using ok

/-- Factor the architectural vector length as a number of
    reservations times a number of sectors per reservation. -/
structure Fabric (l : Length) where
  depth : Nat
  width : Nat
  split : l.sectors = depth * width

namespace Fabric
variable {l : Length} (f : Fabric l)

theorem live : 0 < f.depth := Nat.pos_of_ne_zero fun eq => by
  have h := l.positive
  rw [f.split,eq,Nat.zero_mul] at h; contradiction

theorem positive : 0 < f.width := Nat.pos_of_ne_zero fun eq => by
  have h := l.positive
  rw [f.split,eq,Nat.mul_zero] at h; contradiction

def witness (k t : Nat) := (beats 0 k t).map (Ribbon.stretch f.depth f.live).beat

def code (m : Mode) (k t : Nat) := Ribbon.code f.depth f.live ((trace m k t).map Insn.op)

theorem fits (m : Mode) (k t : Nat) (trips : 0 < t) :
    Saturated supply .write 2 (cost k t f.depth) (f.witness k t) (f.code m k t) :=
  Ribbon.transfer (ops:=(trace m k t).map Insn.op) (base m k t trips) f.live

theorem charged {x : Slice} {k t : Nat} (h : Fit x l k t) :
    x.units = f.width * demand (fee .write) (f.code x.mode k t) := by
  rw [(f.fits _ _ _ h.trips).tight,h.sectors,f.split,cost,turns]
  rw [show 8 = 4*2 from rfl]
  ac_rfl

end Fabric
end Accelerando.Falx
