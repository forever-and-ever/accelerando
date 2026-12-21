import Accelerando.Bounds.Census
import Accelerando.Schedule.Cadence

namespace Accelerando.Joint

/-- A fill still in flight occupies a channel even when the issuing
    instruction no longer occupies a port. -/
structure Pool where
  channels : Nat
  latency : Nat
  openLane : 0 < channels
  delayed : 0 < latency

namespace Pool

structure Fill (p : Pool) where
  lane : Fin p.channels
  start : Nat

def Fill.ready {p : Pool} (f : p.Fill) := f.start+p.latency

variable {K X : Type} {p : Pool} {need : K → Prop} {f : K → p.Fill} {d n g : Nat}

structure Fits (p : Pool) (need : K → Prop) (f : K → p.Fill) (d : Nat) : Prop where
  done : ∀ a, need a → (f a).ready ≤ d
  separate : ∀ a b, need a → need b → (f a).lane = (f b).lane →
    (f a).start ≤ (f b).start → a ≠ b → (f a).ready ≤ (f b).start

/-- No stream order, launch cadence or read granularity is assumed. -/
theorem Fits.floor (ok : p.Fits need f d) (domain : Census.Code X n)
    (key : X → K) (used : ∀ x, need (key x))
    (distinct : ∀ x y, key x = key y → x = y) :
    n*p.latency ≤ d*p.channels := by
  let position (x : X × Fin p.latency) : Fin d × Fin p.channels :=
    let a := f (key x.1)
    ⟨⟨a.start+x.2.val,Nat.lt_of_lt_of_le (Nat.add_lt_add_left x.2.isLt _)
      (ok.done _ (used x.1))⟩,a.lane⟩
  have apart {x y : X} (i j : Fin p.latency)
      (lane : (f (key x)).lane = (f (key y)).lane)
      (order : (f (key x)).start ≤ (f (key y)).start)
      (eq : (f (key x)).start + i.val = (f (key y)).start + j.val) : x = y := by
    apply distinct
    apply Classical.byContradiction
    intro ne
    have h := ok.separate _ _ (used x) (used y) lane order ne
    unfold Fill.ready at h
    omega
  open Census.Code in
    refine count (domain.pair (index _)) ((index _).pair (index _)) position ?_
  rintro ⟨x,i⟩ ⟨y,j⟩ eq
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  have same : (f (key x)).start+i.val = (f (key y)).start+j.val := congrArg Fin.val a
  have xy : x = y := by
    rcases Nat.le_total (f (key x)).start (f (key y)).start with h|h
    · exact apart i j b h same
    exact (apart j i b.symm h same.symm).symm
  subst y
  exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel same))

/-- Keep a base calendar in integers and change the coordinates of
    all starts at once. No divisibility of the latency is needed. -/
structure Scale (p : Pool) (g : Nat) : Prop where
  step : 0 < g
  room : g*p.channels ≤ p.latency

namespace Scale
variable (s : p.Scale g)

def factor (_ : p.Scale g) := g*p.channels

theorem positive : 0 < s.factor := Nat.mul_pos s.step p.openLane

def time (_ : p.Scale g) (i : Nat) := i*p.latency / (g*p.channels)

theorem exactStep (i : Nat) : s.time (i+s.factor) = s.time i + p.latency := by
  unfold time factor
  rw [Nat.add_mul,Nat.add_mul_div_left _ _ (show 0 < g*p.channels from s.positive)]

def clock : Cadence where
  atTick := s.time
  step i := by
    unfold time
    rw [Nat.succ_mul]
    have le := Nat.div_le_div_right (c := g*p.channels)
      (Nat.add_le_add_left s.room (i*p.latency))
    rw [Nat.add_div_right _ (show 0 < g*p.channels from s.positive)] at le
    exact le

def launch (a i : Nat) : p.Fill :=
  ⟨⟨i%p.channels,Nat.mod_lt _ p.openLane⟩,s.time (a+i*g)⟩

theorem delivery (a i : Nat) : (s.launch a i).ready = s.time (a+(i+p.channels)*g) := by
  unfold launch Fill.ready
  rw [Nat.add_mul,Nat.mul_comm p.channels,←Nat.add_assoc]
  exact (s.exactStep _).symm

theorem mono {i j : Nat} (le : i ≤ j) : s.time i ≤ s.time j :=
  s.clock.order.mpr le

theorem rotate {i j a : Nat} (same : (s.launch a i).lane = (s.launch a j).lane)
    (lt : i < j) : (s.launch a i).ready ≤ (s.launch a j).start := by
  have gap : i+p.channels ≤ j := by
    have rem : i%p.channels = j%p.channels := congrArg Fin.val same
    have xi := Nat.mod_add_div i p.channels
    have xj := Nat.mod_add_div j p.channels
    have q : i/p.channels < j/p.channels := by
      apply Nat.lt_of_not_ge
      intro inv
      have := Nat.mul_le_mul_left p.channels inv
      omega
    have more := Nat.mul_le_mul_left p.channels q
    rw [Nat.mul_succ] at more
    omega
  rw [s.delivery]
  exact s.mono (Nat.add_le_add_left (Nat.mul_le_mul_right g gap) a)

theorem schedule (a : Nat) (index : K → Nat) (unique : ∀ x y, need x → need y →
      index x = index y → x = y)
    (budget : ∀ x, need x → s.time (a+(index x+p.channels)*g) ≤ d) :
    p.Fits need (fun k => s.launch a (index k)) d := by
  constructor
  · intro x h
    rw [s.delivery]; exact budget x h
  intro x y hx hy lane order ne
  have lt : index x < index y := by
    have le := s.clock.order.mp order
    have xy := Nat.le_of_add_le_add_left le
    exact Nat.lt_of_le_of_ne (Nat.le_of_mul_le_mul_right xy s.step) (mt (unique x y hx hy) ne)
  exact s.rotate lane lt

end Scale
end Pool
end Accelerando.Joint
