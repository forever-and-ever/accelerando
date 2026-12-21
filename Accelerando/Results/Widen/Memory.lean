import Accelerando.Results.Widen.Kernel

namespace Accelerando.Widen.Slice
open AArch64 (Memory write)
open AArch64.Extend

variable (x : Slice)

def region : Region := ⟨x.p,x.d,x.input x.n,x.output x.n⟩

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
  rw [show write = ByteBank.write from rfl,h,Nat.succ_mul,Nat.add_assoc]

end Accelerando.Widen.Slice
