import Accelerando.Results.Widen.Kernel

namespace Accelerando.Widen.Slice
open AArch64 (Memory write)
open AArch64.Extend

variable (x : Slice)

def region : Region := ⟨x.p,x.d,x.input x.n,x.output x.n⟩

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

theorem safe {i n : Nat} (h : i+n ≤ x.n) (aligned : x.output i % 16 + n*x.mode.dst ≤ 16) :
    x.region.read (x.input i) (n*x.mode.src) ∧ x.region.put (x.output i) (n*x.mode.dst) := by
  unfold region Region.read Region.put
  rw [← x.input_add,← x.output_add]
  exact ⟨⟨Nat.le_add_right ..,Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _⟩,
    Nat.le_add_right ..,Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _,aligned⟩

theorem first : x.d%16 + x.head*x.mode.dst = 16 := by
  have h := x.aligned.2
  unfold head
  generalize x.mode = m at *
  obtain ⟨sz,sign⟩ := m
  cases sz <;> simp [Mode.dst,Mode.lanes,Mode.b] at h ⊢ <;> omega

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

theorem row {i j n : Nat} (live : i+n*x.mode.lanes ≤ x.n) (aligned : x.output i%16 = 0)
    (inside : j < n) :
    x.region.read (x.input i+j*x.mode.stride) x.mode.stride ∧
    x.region.put (x.output i+16*j) 16 := by
  have limit := Nat.mul_le_mul_right x.mode.lanes inside
  rw [Nat.succ_mul] at limit
  have h := x.safe (i := i+j*x.mode.lanes) (n := x.mode.lanes) (by omega)
    (by rw [x.output_group,x.mode.full]; omega)
  rw [x.input_group,x.output_group,x.mode.full] at h
  exact h

theorem putRow (old : Memory) {i j k n : Nat} (live : i+n*x.mode.lanes ≤ x.n)
    (inside : j < n) (past : k ≤ x.n) :
    write (x.render old (i+j*x.mode.lanes)) (x.output i+16*j) 16
      (load x.mode (x.render old k) (x.input i+j*x.mode.stride) x.mode.lanes)
      = x.render old (i+(j+1)*x.mode.lanes) := by
  have limit := Nat.mul_le_mul_right x.mode.lanes inside
  rw [Nat.succ_mul] at limit
  have h := x.put old (i:=i+j*x.mode.lanes) (n:=x.mode.lanes) past (by omega)
  rw [x.input_group,x.output_group,x.mode.full] at h
  rw [h,Nat.succ_mul,Nat.add_assoc]

end Accelerando.Widen.Slice
