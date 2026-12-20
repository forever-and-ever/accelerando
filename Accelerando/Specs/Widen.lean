import Accelerando.Bounds.Sector

namespace Accelerando.Widen

inductive Size where
  | bh | bs | bd | hs | hd | sd
  deriving DecidableEq, Repr

structure Mode where
  size : Size
  signed : Bool
  deriving DecidableEq, Repr

namespace Mode
variable (m : Mode)

def a := match m.size with
  | .bh | .bs | .bd => 0
  | .hs | .hd => 1
  | .sd => 2

def b := match m.size with
  | .bh => 1
  | .bs | .hs => 2
  | .bd | .hd | .sd => 3

def src := 2^m.a
def dst := 2^m.b
def lanes := 2^(4-m.b)
def stride := m.lanes*m.src

theorem s : 0 < m.src := Nat.pow_pos (by decide)
theorem t : 0 < m.dst := Nat.pow_pos (by decide)
theorem l : 0 < m.lanes := Nat.pow_pos (by decide)
theorem ratio : m.src < m.dst := by obtain ⟨sz,u⟩ := m; cases sz <;> cases u <;> decide
theorem full : m.lanes*m.dst = 16 := by obtain ⟨sz,u⟩ := m; cases sz <;> cases u <;> decide
theorem short : m.stride ≤ 8 := by obtain ⟨sz,u⟩ := m; cases sz <;> cases u <;> decide
theorem narrow : m.lanes ≤ 8 := by obtain ⟨sz,u⟩ := m; cases sz <;> cases u <;> decide

/-- Source and destination are contiguous little-endian bytes. -/
def extend (source : Nat → BitVec 8) (i : Nat) : BitVec 8 :=
  let first := i/m.dst*m.src
  let lane := i%m.dst
  if lane < m.src then source (first+lane)
  else if m.signed ∧ 128 ≤ (source (first+(m.src-1))).toNat then 255 else 0

theorem low (source : Nat → BitVec 8) (j : Nat) :
    m.extend source (j*m.dst) = source (j*m.src) := by
  simp [extend,Nat.mul_div_cancel _ m.t,m.s]

theorem slide (source : Nat → BitVec 8) (j i : Nat) :
    m.extend source (j*m.dst+i) = m.extend (fun k => source (j*m.src+k)) i := by
  rw [Nat.mul_comm j m.dst]
  simp [extend,Nat.mul_add_div m.t,Nat.add_mul,Nat.add_assoc]

theorem localize (x y : Nat → BitVec 8) {n : Nat} (same : ∀ k < n*m.src, x k = y k)
    (i : Nat) (hi : i < n*m.dst) : m.extend x i = m.extend y i := by
  have top : i/m.dst < n := (Nat.div_lt_iff_lt_mul m.t).mpr hi
  have length := Nat.mul_le_mul_right m.src top
  rw [Nat.succ_mul] at length
  have h := m.s
  unfold extend
  dsimp only
  split
  · exact same _ (by omega)
  rw [same (i/m.dst*m.src+(m.src-1)) (by omega)]

end Mode

/-- An admitted shape. Sign, width, length and placement are public;
    source and old destination contents are not. -/
structure Slice where
  mode : Mode
  p : Nat
  d : Nat
  n : Nat
  aligned : p % mode.src = 0 ∧ d % mode.dst = 0
  room : p + n*mode.src < 2^64 ∧ d + n*mode.dst < 2^64
  separate : p + n*mode.src ≤ d ∨ d + n*mode.dst ≤ p
  large : 26 ≤ (d%16+n*mode.dst+15)/16

namespace Slice
variable (x : Slice)

def units := (x.d%16+x.n*x.mode.dst+15)/16
def turns := (x.units-2)/8
def rest := (x.units-2)%8
def head := x.mode.lanes - (x.d / x.mode.dst) % x.mode.lanes
def last := 1 + (x.n-x.head-1)%x.mode.lanes
def tail := x.rest*x.mode.lanes + (x.last-1)
def input (i : Nat) := x.p + i*x.mode.src
def output (i : Nat) := x.d + i*x.mode.dst

theorem full : 3 ≤ x.turns := by
  have : 26 ≤ x.units := x.large
  unfold turns
  omega

theorem small : x.rest < 8 := Nat.mod_lt _ (by decide)

theorem shape : x.units = 2 + 8*x.turns + x.rest := by
  have : 26 ≤ x.units := x.large
  unfold rest turns
  omega

theorem charged : (sectors 16 x.d (x.n*x.mode.dst)).length = x.units := by
  have := x.large
  simp only [sectors,List.length_range',units]
  split <;> omega

theorem pos : 0 < x.head ∧ x.head ≤ x.mode.lanes ∧ 0 < x.last ∧ x.last ≤ x.mode.lanes := by
  have := Nat.mod_lt (x.d / x.mode.dst) x.mode.l
  have := Nat.mod_lt (x.n-x.head-1) x.mode.l
  unfold last head at *
  omega

theorem length : x.n ≤ x.n*x.mode.src := Nat.le_mul_of_pos_right x.n x.mode.s

theorem bounds {i : Nat} (h : i ≤ x.n) : x.input i < 2^64 ∧ x.output i < 2^64 :=
  ⟨Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _) x.room.1,
   Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _) x.room.2⟩

theorem input_add (i j : Nat) : x.input (i+j) = x.input i + j*x.mode.src := by
  simp [input,Nat.add_mul,Nat.add_assoc]

theorem output_add (i j : Nat) : x.output (i+j) = x.output i + j*x.mode.dst := by
  simp [output,Nat.add_mul,Nat.add_assoc]

theorem start : x.output x.head % 16 = 0 := by
  have aligned := x.aligned.2
  unfold output head
  cases x with
  | mk m p d n =>
    obtain ⟨sz,sign⟩ := m
    cases sz <;> simp [Mode.dst,Mode.lanes,Mode.b] at aligned ⊢ <;> omega

theorem layout : x.n = x.head + (8*x.turns+x.rest)*x.mode.lanes + x.last := by
  have bound := x.large
  have aligned := x.aligned.2
  have size := x.shape
  generalize x.turns = k, x.rest = r at *
  unfold last head units at *
  generalize x.mode = m at *
  obtain ⟨sz,sign⟩ := m
  cases sz <;> simp [Mode.dst,Mode.lanes,Mode.b] at bound aligned size ⊢ <;> omega

end Slice
end Accelerando.Widen
