import Accelerando.ISA.AArch64.Fission

namespace Accelerando.AArch64.Extend.Fission

private theorem high {code : List Insn} {pc : Nat} {i : Insn}
    (atPc : code[pc]? = some i) :
    (bytes code)[pc*4+3]? = some (i.word/16777216) := by
  induction code generalizing pc with
  | nil => simp at atPc
  | cons j xs ih =>
    cases pc with
    | zero =>
      obtain rfl : j = i := Option.some.inj atPc
      rfl
    | succ pc =>
      have equal := ih (pc:=pc) (by simpa using atPc)
      rw [show (pc+1)*4+3 = pc*4+3+4 by omega]
      exact equal

variable {code : List Insn} {a b : Nat → Bool} {pc v w n k : Nat}

private theorem byte (legal : code.all Insn.valid)
    (hit : code[pc]? = some (.pair v w n k)) (split : Nat → Bool) :
    (bytes (image code split))[loc code split pc*4+3]? =
    some (if split pc then 0x3d else 0xad) := by
  have h := fetch split hit 0 (bounds code split pc).1
  have proof := List.all_eq_true.mp legal _ (List.mem_iff_getElem?.mpr ⟨_,hit⟩)
  simp [Insn.valid] at proof
  simp only [emit,get,hit,Option.getD_some,Nat.add_zero] at h
  cases value : split pc <;> rw [value] at h
  · have p := high (i:=.pair v w n k) h
    simp only [p,Insn.word,Bool.false_eq_true,ite_false,Option.some.injEq]
    omega
  have p := high (i:=.write v n k) h
  simp only [p,Insn.word,ite_true,Option.some.injEq]
  omega

variable (valid : code.all Insn.valid)
    (equal : bytes (image code a) = bytes (image code b))
include valid equal

private theorem bit (hit : code[pc]? = some (.pair v w n k))
    (address : loc code a pc = loc code b pc) : a pc = b pc := by
  have v := byte valid hit a
  rw [equal,address,byte valid hit b] at v
  cases ha : a pc <;> cases hb : b pc <;> simp [ha,hb] at v ⊢

private theorem addresses (i : Nat) : loc code a i = loc code b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have len : width code a i = width code b i := by
      unfold width get
      cases h : code[i]? with
      | none => rfl
      | some x =>
        cases x <;> try rfl
        rw [bit valid equal h ih]
    change loc code a i + width code a i = loc code b i + width code b i
    rw [ih,len]

theorem choice (hit : code[pc]? = some (.pair v w n k)) : a pc = b pc :=
  bit valid equal hit (addresses valid equal pc)

end Accelerando.AArch64.Extend.Fission
