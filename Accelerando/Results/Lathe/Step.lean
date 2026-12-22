import Accelerando.Results.Lathe.Kernel

namespace Accelerando.Lathe
open Widen X86.SysV X86.AVX2
open ByteBank (write)

variable (x : Slice)

def width (m : Mode) := 2*m.lanes
def take (m : Mode) := 2*m.stride

theorem sourceAt (i j : Nat) :
    x.input (i+j*width x.mode) = x.input i+j*take x.mode := by
  rw [x.input_add,Nat.mul_assoc,width,Nat.mul_assoc,take,Mode.stride]

theorem destAt (i j : Nat) :
    x.output (i+j*width x.mode) = x.output i+j*32 := by
  rw [x.output_add,Nat.mul_assoc,width,Nat.mul_assoc,x.mode.full]

variable {x} {i j : Nat} {s : Entry}

def patch (x : Slice) (old : X86.Memory) (i j : Nat) :=
  x.render old (i+j*width x.mode)

theorem advance (old : X86.Memory) (space : i+4*width x.mode ≤ x.n) (good : j < 4) :
    write (patch x old i j) (x.output i+j*32) 32
      (load x.mode (x.render old i) (x.input i+j*take x.mode) (width x.mode)) =
        patch x old i (j+1) := by
  have room := Nat.mul_le_mul_right (width x.mode) good
  rw [Nat.succ_mul] at room
  have ok := x.put old (i:=i+j*width x.mode) (k:=i) (n:=width x.mode)
    (by omega) (by omega)
  rw [sourceAt,destAt,show width x.mode*x.mode.dst = 32 by rw [width,Nat.mul_assoc,x.mode.full]] at ok
  rw [patch,patch,ok,Nat.succ_mul,Nat.add_assoc]

theorem access (space : i+4*width x.mode ≤ x.n) (d : x.output i%32 = 0)
    (good : j < 4) :
    (x.p ≤ x.input i+j*take x.mode ∧ x.input i+j*take x.mode+take x.mode ≤ x.input x.n) ∧
    (x.d ≤ x.output i+j*32 ∧ x.output i+j*32+32 ≤ x.output x.n ∧ (x.output i+j*32)%32 = 0) := by
  have r := Nat.add_le_add_left (Nat.mul_le_mul_right x.mode.src space) x.p
  have w := Nat.add_le_add_left (Nat.mul_le_mul_right x.mode.dst space) x.d
  change x.input (i+4*width x.mode) ≤ x.input x.n at r
  change x.output (i+4*width x.mode) ≤ x.output x.n at w
  rw [sourceAt] at r
  rw [destAt] at w
  have bound := Nat.mul_le_mul_right (take x.mode) good
  rw [Nat.succ_mul] at bound
  unfold Slice.input Slice.output at *
  omega

structure At (x : Slice) (old : X86.Memory) (i : Nat) (s : Entry) : Prop where
  p : num s 7 = x.input i
  d : num s 2 = x.output i
  n : num s 6 + i = x.n
  aligned : x.output i%32 = 0
  data : s.data = x.render old i

variable {old : X86.Memory}

theorem writes (h : At x old i s) (space : i+4*width x.mode ≤ x.n) :
    (lap (block x.mode) s).data = x.render old (i+4*width x.mode) := by
  have row (k) (hk : k < 4) := advance old space (j:=k) hk
  have a := row 0 (by decide)
  have b := row 1 (by decide)
  have c := row 2 (by decide)
  have d := row 3 (by decide)
  simp only [Nat.zero_mul,Nat.one_mul,Nat.add_zero,take,width,
    show patch x old i 0 = x.render old i by simp [patch]] at a b c d
  have p := h.p
  have out := h.d
  simp +decide only [lap,block,List.foldl_cons,List.foldl_nil,step,num,ite_true,ite_false] at p out ⊢
  rw [h.data,p,out,Nat.add_zero,Nat.add_zero,a,b,c,d]
  rfl

theorem legal (h : At x old i s) (space : i+4*width x.mode ≤ x.n) : safe x s (block x.mode) := by
  have ok (k : Nat) (small : k < 4) := access space h.aligned small
  have p := h.p
  have d := h.d
  simp only [block,safe,permits,step,num] at p d ⊢
  rw [p,d]
  have h0 := ok 0 (by decide)
  have h1 := ok 1 (by decide)
  simp only [Nat.zero_mul,Nat.one_mul,Nat.add_zero] at h0 h1
  exact ⟨h0.1,h1.1,(ok 2 (by decide)).1,(ok 3 (by decide)).1,h0.2,h1.2,
    (ok 2 (by decide)).2,(ok 3 (by decide)).2,trivial,trivial,trivial,trivial,trivial⟩

end Accelerando.Lathe
