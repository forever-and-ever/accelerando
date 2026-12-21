import Accelerando.Core.ByteBank
import Accelerando.Specs.Widen

namespace Accelerando.Widen
open ByteBank

def load (m : Mode) (mem : Memory) (base lanes : Nat) : Memory :=
  fun i => if i < lanes*m.dst then m.extend (fun j => mem (base+j)) i else 0

namespace Slice
variable (x : Slice)

def answer (old : Memory) := x.mode.extend fun i => old (x.p+i)

def render (old : Memory) (k : Nat) := write old x.d (k*x.mode.dst) (x.answer old)

theorem empty (old : Memory) : x.render old 0 = old := by
  funext i
  simp [render,write]
  omega

theorem unchanged (old : Memory) {k : Nat} (extent : k ≤ x.n) {i : Nat}
    (hi : i < x.n*x.mode.src) : x.render old k (x.p+i) = old (x.p+i) := by
  have := Nat.mul_le_mul_right x.mode.dst extent
  have := x.separate
  exact if_neg (by omega)

/-- The load can precede earlier writes or follow them. In both
    cases read from the actual memory of the executing machine. -/
theorem put (old : Memory) {i k n : Nat} (past : k ≤ x.n) (room : i+n ≤ x.n) :
    write (x.render old i) (x.output i) (n*x.mode.dst)
      (load x.mode (x.render old k) (x.input i) n) = x.render old (i+n) := by
  funext j
  have endAt : x.d+(i+n)*x.mode.dst = x.output i + n*x.mode.dst := x.output_add i n
  have cursor : x.output i = x.d + i*x.mode.dst := rfl
  have permission := Nat.mul_le_mul_right x.mode.src room
  rw [Nat.add_mul] at permission
  by_cases range : x.output i ≤ j ∧ j < x.output i+n*x.mode.dst
  · have offset : j-x.d = i*x.mode.dst + (j-x.output i) := by omega
    have size : j-x.output i < n*x.mode.dst := by omega
    rw [write,if_pos range,load,if_pos size,render,render,write,
      if_pos (show x.d ≤ j ∧ j < x.d+(i+n)*x.mode.dst by omega),offset,answer,x.mode.slide]
    apply x.mode.localize _ _ _ _ size
    intro a ha
    rw [input,Nat.add_assoc]
    exact x.unchanged old past (by omega)
  rw [write,if_neg range,render,render,write,write]
  split <;> split <;> first | rfl | omega

theorem input_group (i k : Nat) : x.input (i+k*x.mode.lanes) = x.input i+k*x.mode.stride := by
  rw [x.input_add,Mode.stride,Nat.mul_assoc]

theorem output_group (i k : Nat) : x.output (i+k*x.mode.lanes) = x.output i+16*k := by
  rw [x.output_add,Nat.mul_assoc,x.mode.full,Nat.mul_comm k]

end Slice
end Accelerando.Widen
