import Accelerando.ISA.AArch64.Gather

namespace Accelerando.Fold
open AArch64 Harvest Words Tile

variable {n : Nat} {op : Op} {code : List Nat} {d : Deck n}

def leaves : Expr n → List (Key n)
  | .read k => [k]
  | .binary _ a b => leaves a ++ leaves b

def same (op : Op) : Expr n → Bool
  | .read _ => true
  | .binary p a b => op == p && same op a && same op b

theorem reduce (x : Puncture.Board n 8 Words.Byte) {e : Expr n} (ok : same op e) :
    evaluate x e = op.fuse.gather (fun i => pack (fun j => x j i)) ((leaves e).map Prod.fst) := by
  induction e with
  | read k => exact (op.fuse.right (cell x k)).symm
  | binary p a b left right =>
    simp only [same,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨rfl,l⟩,r⟩ := ok
    rw [leaves,List.map_append,Fuse.append,← left l,← right r]
    rfl

def complete (op : Op) (e : Expr n) :=
  same op e && decide (((leaves e).map Prod.fst).Perm (List.finRange n))

theorem evaluated (x : Puncture.Board n 8 Words.Byte) {e : Expr n} (ok : complete op e) :
    evaluate x e = result op x := by
  obtain ⟨hom,order⟩ := Bool.and_eq_true_iff.mp ok
  rw [reduce x hom]
  exact op.fuse.perm _ (of_decide_eq_true order)

theorem verified {branch : Bool} (dec : readback n branch code = some d) (ok : complete op d.root) :
    Uniform (machine n branch code) (Harvest.contract n op) d := by
  obtain ⟨is,body,asm⟩ := Option.bind_eq_some_iff.mp dec
  apply Uniform.graph
  intro s _
  obtain ⟨safe,frame,answer⟩ := evaluate_body s asm
  refine ⟨execute s is,⟨is,body,asm,safe,rfl⟩,⟨frame,rfl,answer.trans (evaluated _ ok)⟩,?_⟩
  rintro t e ⟨is',body',asm',_,rfl⟩
  cases Option.some.inj (body.symm.trans body')
  exact ⟨rfl,Option.some.inj (asm.symm.trans asm')⟩

/-- Fixed nonsecret context, freely varying input bytes. -/
def mount (x : Puncture.Board n 8 Words.Byte) : Entry :=
  ⟨caller,fun addr =>
    let k := addr - 65536
    if h : 65536 ≤ addr ∧ k / 8 < n then x ⟨k%8,by omega⟩ ⟨k/8,h.2⟩ else 0⟩

theorem reads (x : Puncture.Board n 8 Words.Byte) : Harvest.input (mount x) = x := by
  funext j i
  have b : base caller 0 = 65536 := by decide
  simp only [Harvest.input,mount,b]
  let k := 65536 + 8*i.val + j.val - 65536
  have h : 65536 ≤ 65536 + 8*i.val + j.val ∧ k / 8 < n := by dsimp [k]; omega
  rw [dif_pos h]
  have col : (⟨k%8,by omega⟩ : Fin 8) = j := Fin.ext (by dsimp [k]; omega)
  have row : (⟨k/8,h.2⟩ : Fin n) = i := Fin.ext (by dsimp [k]; omega)
  exact congr (congrArg x col) row

theorem fixed (x : Puncture.Board n 8 Words.Byte) (addr : Nat)
    (out : addr < 65536 ∨ 65536 + 8*n ≤ addr) : (mount x).data addr = 0 := by
  simp only [mount]
  split
  · omega
  rfl

def experiment (n : Nat) (op : Op) (small : n ≤ 16) :
    Experiment (Harvest.contract n op) (result op (n := n)) where
  start := mount
  legal _ := by
    refine ⟨by change (caller.sp.toNat % 16 = 0 ∧ caller.nep = false); decide,by
      change base caller 0 % 8 = 0
      decide,?_⟩
    change base caller 0 + 8*n ≤ 2^64
    rw [show base caller 0 = 65536 by decide]
    omega
  extract s := s.regs.x 0
  result x _ post := post.2.2.trans (congrArg _ (reads x))

end Accelerando.Fold
