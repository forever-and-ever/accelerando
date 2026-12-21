import Accelerando.Results.Utf8.Passage

namespace Accelerando.Utf8
set_option maxRecDepth 4096
open ISA X86 X86.Vex X86.SysV

abbrev Legal := (Slice.function answer).pre
abbrev entered (e : Slice.Entry) := act (enter e) Text.entry

variable {e : Slice.Entry}

private theorem clean (e : Slice.Entry) : (entered e).cpu.v 0 = Packed.fill 0 := by
  funext i
  exact BitVec.xor_self

private theorem combine (m : Memory) (base n k : Nat) :
    patch (patch m base n (Packed.fill 0)) (base+n) k (Packed.fill 0) =
    patch m base (n+k) (Packed.fill 0) := by
  funext i
  simp only [patch,Packed.fill]
  split <;> split <;> first | rfl | omega | split <;> first | rfl | omega

private def blank (m : Memory) (p : Nat) (v : Stream) :=
  patch (patch (patch (patch m p 32 v) (p+32) 32 v) (p+64) 32 v) (p+96) 32 v

private theorem blanked (m : Memory) (p : Nat) :
    blank m p (Packed.fill 0) = patch m p 128 (Packed.fill 0) := by
  unfold blank
  rw [combine m p 32 32,combine m p 64 32,combine m p 96 32]

private theorem room (ok : Legal e) :
    scratch e + 128 = (sp e.regs).toNat ∧ scratch e < 2^64 := by
  have h : 128 ≤ (sp e.regs).toNat := ok.1.1
  have := (sp e.regs).isLt
  unfold scratch; omega

private theorem apart (ok : Legal e) :
    Slice.size e = 0 ∨ Slice.base e + Slice.size e ≤ scratch e ∨
      scratch e + 128 ≤ Slice.base e := by
  have sep : Slice.separate 128 e := ok.2.2.2
  unfold Slice.separate at sep
  have := room ok; omega

private theorem copySafe (ok : Legal e) (lt : Slice.size e < 128) :
    Safe e (entered e) Text.copy := by
  have addr := room ok
  have fit := exactWord addr.2
  have use (i : Nat) (small : i ≤ 96) :
      ((BitVec.ofNat 64 (scratch e)).toNat+i < 2^64) ∧
      Private e ((BitVec.ofNat 64 (scratch e)).toNat+i) 32 := by
    have := (sp e.regs).isLt
    unfold Private; omega
  have zero : Addr.Live ⟨4,-128,none⟩ (entered e).cpu := ⟨ok.1.1,addr.2⟩
  refine ⟨trivial,trivial,?_,?_,?_,?_,?_,?_,?_,trivial,trivial⟩
  · exact zero
  · exact ⟨⟨Nat.zero_le _,(use 0 (by decide)).1⟩,(use 0 (by decide)).2⟩
  · exact ⟨⟨Nat.zero_le _,(use 32 (by decide)).1⟩,(use 32 (by decide)).2⟩
  · exact ⟨⟨Nat.zero_le _,(use 64 (by decide)).1⟩,(use 64 (by decide)).2⟩
  · exact ⟨⟨Nat.zero_le _,(use 96 (by decide)).1⟩,(use 96 (by decide)).2⟩
  · refine ⟨ok.1.2.2.2.1,⟨Nat.le_refl _,Nat.le_refl _⟩,?_,?_⟩
    · change Private e (BitVec.ofNat 64 (scratch e)).toNat (Slice.size e)
      unfold Private; omega
    change Slice.size e = 0 ∨
      Slice.base e + Slice.size e ≤ (BitVec.ofNat 64 (scratch e)).toNat ∨
      (BitVec.ofNat 64 (scratch e)).toNat + Slice.size e ≤ Slice.base e
    have := apart ok; omega
  exact zero

private theorem copied (ok : Legal e) (lt : Slice.size e < 128) :
    Stencil.block 128 (fun i => (act (entered e) Text.copy).mem (scratch e+i)) =
      Stencil.block 128 (Stencil.pad 0 (Slice.size e) (fun i => e.data (Slice.base e+i))) := by
  let dst := (BitVec.ofNat 64 (scratch e)).toNat
  let buf := blank e.data dst ((entered e).cpu.v 0)
  have raw : (act (entered e) Text.copy).mem =
      patch buf dst (Slice.size e) (fun i => buf (Slice.base e+i)) := rfl
  rw [raw]
  unfold buf dst
  rw [exactWord (room ok).2,clean,blanked]
  unfold Stencil.block
  apply congrArg List.ofFn
  funext i
  have := apart ok
  simp only [patch,Stencil.pad,Nat.le_add_right,true_and,Nat.add_lt_add_iff_left,
    Nat.add_sub_cancel_left,Packed.fill]
  split
  · rw [if_neg (by omega)]
  rw [if_pos i.isLt]

def opening (e : Slice.Entry) := code (Text.entry ++ [Text.direct]) ++
  if 128 ≤ Slice.size e then [] else trace (entered e) Text.copy

private theorem stage (s : Vex.State) (ok : Legal e)
    (origin : gpr s.cpu 7 = scratch e) (len : gpr s.cpu 6 = 128)
    (zero : gpr s.cpu 0 = 0) (clear : s.cpu.v 0 = Packed.fill 0)
    (eq : Stencil.block 128 (fun i => s.mem (scratch e+i)) =
      Stencil.block 128 (Stencil.pad 0 (Slice.size e) (fun i => e.data (Slice.base e+i))))
    (lt : Slice.size e < 128) :
    ∃ d : Buffer e, d.Ready s ∧ d.Sound ∧ d.ptr = scratch e ∧ d.n = 128 := by
  have space := room ok
  have top := (sp e.regs).isLt
  let d : Buffer e :=
    ⟨scratch e,128,s.mem,Nat.le_refl _,by omega,Or.inr ⟨Nat.le_refl _,by omega⟩⟩
  exact ⟨d,⟨rfl,origin,len,zero,clear⟩,
    (iff_of_eq (congrArg Valid eq)).trans (extend (Nat.le_of_lt lt)),rfl,rfl⟩

def origin (e : Slice.Entry) := if 128 ≤ Slice.size e then Slice.base e else scratch e
def extent (e : Slice.Entry) := max 128 (Slice.size e)

theorem openPath (ok : Legal e) :
    ∃ (d : Buffer e) (s : Vex.State), Path e 0 (enter e) (opening e) 14 s ∧
      d.Ready s ∧ d.Sound ∧
      d.ptr = origin e ∧ d.n = extent e := by
  have go : Path e 0 (enter e) (code (Text.entry ++ [Text.direct]))
      (if 128 ≤ Slice.size e then 14 else 4) (entered e) := by
    have p := line (pc:=0) (ops:=Text.entry) (s:=enter e)
      (by decide) (e:=e) ⟨trivial,trivial,trivial,trivial⟩
    refine p.link (jumpTo (pc:=3) (cc:=.atLeast) (wide:=false) (dst:=14)
      (by decide) rfl ?_)
    change (if !(some (decide (Slice.size e < 128))).getD false then 14 else 4) = _
    simp
  unfold opening
  split
  · next large =>
    rw [if_pos large] at go
    rw [List.append_nil]
    let d : Buffer e :=
      ⟨Slice.base e,Slice.size e,e.data,large,ok.2.2.1,Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩⟩
    exact ⟨d,_,go,⟨rfl,rfl,rfl,rfl,clean e⟩,Iff.rfl,
      (if_pos large).symm,(Nat.max_eq_right large).symm⟩
  next small =>
    rw [if_neg small] at go
    have lt := Nat.lt_of_not_ge small
    have step := line (pc:=4) (by decide) (copySafe ok lt)
    obtain ⟨d,ready,sound,ptr,len⟩ := stage (act (entered e) Text.copy) ok (exactWord (room ok).2)
      rfl rfl (clean e) (copied ok lt) lt
    exact ⟨d,_,go.link step,ready,sound,ptr.trans (if_neg small).symm,
      len.trans (Nat.max_eq_left (Nat.le_of_lt lt)).symm⟩

end Accelerando.Utf8
