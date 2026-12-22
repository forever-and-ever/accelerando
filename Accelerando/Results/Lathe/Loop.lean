import Accelerando.Results.Lathe.Step

namespace Accelerando.Lathe
open Widen X86.SysV X86.AVX2

variable {x : Slice} {t k i : Nat} {old : X86.Memory} {s : Entry}

def Strong (x : Slice) (s : Entry) (k : Nat) (y : Entry) :=
  abi.ready y.regs ∧ abi.expect y.regs = abi.expect s.regs ∧
  ∃ i, i+k*(4*width x.mode) = x.n ∧ At x s.data i y

set_option maxRecDepth 4096 in
theorem intact (m : Mode) (r : abi.ready s.regs) :
    let y := lap (block m) s
    abi.ready y.regs ∧ abi.expect y.regs = abi.expect s.regs := by
  refine ⟨r,?_⟩
  have same : (fun j : Fin 4 => (lap (block m) s).regs.gpr (12+j.val)) =
      fun j => s.regs.gpr (12+j.val) := by
    funext j
    have test (r : Nat) (h : r ≠ 2) (k : r ≠ 6) (l : r ≠ 7) :
        (lap (block m) s).regs.gpr r = s.regs.gpr r := by
      change (if r = 6 then _ else if r = 2 then _ else if r = 7 then _ else s.regs.gpr r) = _
      rw [if_neg k,if_neg h,if_neg l]
    apply test <;> omega
  change view _ _ _ = view _ _ _
  rw [view,view,same]
  rfl

theorem next (h : At x old i s) (bound : i+(k+1)*(4*width x.mode) = x.n)
    (small : x.n < 2^64) :
    let y := lap (block x.mode) s
    At x old (i+4*width x.mode) y ∧ (y.regs.zero = true ↔ k = 0) := by
  have fit := x.room
  have rem := h.n
  have widthPos : 0 < width x.mode := Nat.mul_pos (by decide) x.mode.l
  rw [Nat.succ_mul] at bound
  have endAt : i+4*width x.mode ≤ x.n := by omega
  have p : x.input (i+4*width x.mode) < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ endAt) _) fit.1
  have d : x.output (i+4*width x.mode) < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ endAt) _) fit.2
  rw [sourceAt] at p
  rw [destAt] at d
  have w : 4*width x.mode = 8*x.mode.lanes := by unfold width;omega
  have z : BitVec.ofNat 64 (num s 6 + 2^64 - 8*x.mode.lanes) =
      BitVec.ofNat 64 (k*(4*width x.mode)) := by
    rw [show num s 6 + 2^64 - 8*x.mode.lanes = k*(4*width x.mode)+2^64 by omega]
    apply BitVec.eq_of_toNat_eq
    simp
  have lo : k*(4*width x.mode) < 2^64 := by omega
  refine ⟨⟨?_,?_,?_,?_,writes h endAt⟩,?_⟩
  · change (BitVec.ofNat 64 (num s 7+4*take x.mode)).toNat = _
    rw [sourceAt,h.p,BitVec.toNat_ofNat,Nat.mod_eq_of_lt p]
  · change (BitVec.ofNat 64 (num s 2+128)).toNat = _
    rw [destAt,h.d,BitVec.toNat_ofNat,Nat.mod_eq_of_lt d]
  · change (BitVec.ofNat 64 (num s 6+2^64-8*x.mode.lanes)).toNat + _ = _
    rw [z,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo]
    omega
  · rw [destAt]
    have := h.aligned
    omega
  change ((BitVec.ofNat 64 (num s 6+2^64-8*x.mode.lanes) == 0) = true ↔ _)
  rw [z,beq_iff_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo]
  simp [Nat.mul_eq_zero,Nat.ne_of_gt widthPos]

theorem execute (f : Fit x t) (ok : (contract x).pre s) :
    ∃ y, loop x (block x.mode) s t y ∧
      (contract x).post s {y with regs := resume y.regs} := by
  have tick (k : Nat) (y) (h : Strong x s (k+1) y) :
      safe x y (block x.mode) ∧ Strong x s k (lap (block x.mode) y) ∧
      ((lap (block x.mode) y).regs.zero = true ↔ k = 0) := by
    obtain ⟨ready,frame,i,eq,inv⟩ := h
    obtain ⟨post,exit⟩ := next inv eq f.range
    rw [Nat.succ_mul] at eq
    have kept := intact x.mode ready
    exact ⟨legal inv (by omega),⟨kept.1,kept.2.trans frame,_,by omega,post⟩,exit⟩
  have shape := f.size
  rw [Nat.mul_comm 4,Nat.mul_assoc] at shape
  obtain ⟨pre,p,n,d⟩ := ok
  have start : Strong x s t s := by
    refine ⟨pre,rfl,0,by rw [Nat.zero_add,shape];rfl,?_⟩
    constructor <;> simp [Slice.input,Slice.output,p,n,d,f.base,x.empty]
  obtain ⟨y,ran,ready,same,i,h,out⟩ :=
    ISA.Loop.countdown (safe:=fun y => safe x y (block x.mode))
      (step:=lap (block x.mode)) (done:=fun y => y.regs.zero)
      (Strong x s) tick (show 0 < t by have := f.trips;omega) start
  have size : i = x.n := by simpa using h
  exact ⟨_,ran,(resumed _ ready).trans same,size ▸ out.data⟩

theorem correct (f : Fit x t) :
    Uniform (cpu x (program x.mode)) (contract x) (trace (block x.mode) t) := by
  apply Uniform.graph
  intro s ok
  obtain ⟨_,ran,out⟩ := execute f ok
  refine ⟨_,⟨_,_,_,parsed x.mode,ran,rfl,rfl⟩,out,?_⟩
  rintro _ _ ⟨_,_,_,read,other,rfl,rfl⟩
  obtain rfl := Option.some.inj (read.symm.trans (parsed x.mode))
  obtain ⟨rfl,rfl⟩ := ISA.Loop.unique ran other
  exact ⟨rfl,rfl⟩

end Accelerando.Lathe
