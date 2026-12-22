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

/-- Count whole fills per channel in any rectangular time cut.
    Two starts in the same latency bin cannot use one channel. -/
theorem Fits.blocks {a : Nat} (ok : p.Fits need f d) (domain : Census.Code X n)
    (key : X → K) (used : ∀ x, need (key x) ∧ a ≤ (f (key x)).start)
    (distinct : ∀ x y, key x = key y → x = y) :
    n ≤ (d-a)/p.latency*p.channels := by
  let bin := fun k => ((f k).start-a)/p.latency
  have step {k t} (low : a ≤ (f k).start) (high : (f k).ready ≤ t) :
      bin k < (t-a)/p.latency := by
    unfold Fill.ready at high
    have h := Nat.div_le_div_right (c:=p.latency)
      (show (f k).start-a + p.latency ≤ t-a by omega)
    rw [Nat.add_div_right _ p.delayed] at h
    exact h
  let position (x : X) : Fin ((d-a)/p.latency) × Fin p.channels :=
    ⟨⟨bin (key x),step (used x).2 (ok.done _ (used x).1)⟩,(f (key x)).lane⟩
  have apart {x y : X} (lane : (f (key x)).lane = (f (key y)).lane)
      (order : (f (key x)).start ≤ (f (key y)).start)
      (eq : bin (key x) = bin (key y)) : x = y := by
    apply distinct
    apply Classical.byContradiction
    intro ne
    have h := ok.separate _ _ (used x).1 (used y).1 lane order ne
    exact Nat.ne_of_lt (step (used x).2 h) eq
  open Census.Code in
    refine count domain ((index _).pair (index _)) position ?_
  intro x y eq
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  rcases Nat.le_total (f (key x)).start (f (key y)).start with h|h
  · exact apart b h (congrArg Fin.val a)
  exact (apart b.symm h (congrArg Fin.val a.symm)).symm

theorem area {d : Nat} (fit : n ≤ d/p.latency*p.channels) :
    n*p.latency ≤ d*p.channels := by
  have h := Nat.mul_le_mul_right p.latency fit
  rw [Nat.mul_assoc,Nat.mul_comm p.channels,← Nat.mul_assoc] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.div_mul_le_self d p.latency))

theorem Fits.floor (ok : p.Fits need f d) (domain : Census.Code X n)
    (key : X → K) (used : ∀ x, need (key x))
    (distinct : ∀ x y, key x = key y → x = y) :
    n*p.latency ≤ d*p.channels :=
  area (ok.blocks domain key (a:=0) (fun x => ⟨used x,Nat.zero_le _⟩) distinct)

theorem pitch {i j h : Nat} (rem : i%h = j%h) (lt : i < j) : i+h ≤ j := by
  have xi := Nat.mod_add_div i h
  have xj := Nat.mod_add_div j h
  have q : i/h < j/h := by
    apply Nat.lt_of_not_ge
    intro inv
    have := Nat.mul_le_mul_left h inv
    omega
  have more := Nat.mul_le_mul_left h q
  rw [Nat.mul_succ] at more
  omega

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
  have gap := pitch (h:=p.channels) (congrArg Fin.val same) lt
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
