import Accelerando.Bounds.Fold

namespace Accelerando.Words
open Puncture

abbrev Word := BitVec 64
abbrev Byte := BitVec 8
abbrev Digits := Fin 8 → Byte

inductive Op where
  | sum | xor
  deriving DecidableEq, Repr

def Op.fuse : Op → Fuse Word
  | .sum => ⟨0,(· + ·),BitVec.zero_add,BitVec.add_assoc,BitVec.add_comm⟩
  | .xor => ⟨0,(· ^^^ ·),fun _ => BitVec.zero_xor,BitVec.xor_assoc,BitVec.xor_comm⟩

def pack (v : Digits) : Word :=
  v 7 ++ (v 6 ++ (v 5 ++ (v 4 ++ (v 3 ++ (v 2 ++ (v 1 ++ v 0))))))

private theorem parts {l r : Nat} {x y : BitVec l} {a b : BitVec r} :
    x ++ a = y ++ b ↔ x = y ∧ a = b := by
  constructor
  · intro eq
    constructor
    · simpa only [BitVec.extractLsb'_append_eq_left] using
        congrArg (fun v => BitVec.extractLsb' r l v) eq
    simpa only [BitVec.extractLsb'_append_eq_right] using
      congrArg (fun v => BitVec.extractLsb' 0 r v) eq
  rintro ⟨rfl,rfl⟩
  rfl

theorem injective (x y : Digits) (eq : pack x = pack y) : x = y := by
  unfold pack at eq
  obtain ⟨e7,eq⟩ := parts.mp eq
  obtain ⟨e6,eq⟩ := parts.mp eq
  obtain ⟨e5,eq⟩ := parts.mp eq
  obtain ⟨e4,eq⟩ := parts.mp eq
  obtain ⟨e3,eq⟩ := parts.mp eq
  obtain ⟨e2,eq⟩ := parts.mp eq
  obtain ⟨e1,e0⟩ := parts.mp eq
  apply funext
  simp only [Fin.forall_fin_succ]
  exact ⟨e0,e1,e2,e3,e4,e5,e6,e7,fun i => Fin.elim0 i⟩

def place (j : Fin 8) (x : Byte) := x.setWidth 64 <<< (8*j.val)

private theorem insert {m : Nat} (op : Op) (x : Byte) (y : BitVec m) :
    (x ++ y).setWidth 64 = op.fuse.mix (x.setWidth 64 <<< m) (y.setWidth 64) := by
  rw [BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
  have gap : (x.setWidth 64 <<< m) &&& y.setWidth 64 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    by_cases h : i < m
    · simp [h]
    have past : y.getLsbD i = false := Bool.eq_false_iff.mpr (fun e => h (BitVec.lt_of_getLsbD e))
    simp [past]
  cases op with
  | sum => exact (BitVec.add_eq_or_of_and_eq_zero _ _ gap).symm
  | xor =>
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    have both := congrArg (fun a => BitVec.getLsbD a i) gap
    simp only [Op.fuse,BitVec.getLsbD_and,BitVec.getLsbD_or,
      BitVec.getLsbD_xor,BitVec.getLsbD_zero] at both ⊢
    revert both
    generalize (x.setWidth 64 <<< m).getLsbD i = a
    generalize (y.setWidth 64).getLsbD i = b
    cases a <;> cases b <;> decide

theorem expand (op : Op) (v : Digits) :
    pack v = op.fuse.gather (fun j => place j (v j)) [7,6,5,4,3,2,1,0] := by
  rw [← BitVec.setWidth_eq (pack v)]
  simp only [pack,insert op,Fuse.gather,Fuse.right]
  rw [show place 0 (v 0) = (v 0).setWidth 64 by simp [place]]
  rfl

def result (op : Op) {n : Nat} (x : Board n 8 Byte) :=
  op.fuse.gather (fun i => pack (fun j => x j i)) (List.finRange n)

/-- Each column of a record can be permuted independently. This
    includes addition with carries across columns. -/
theorem shuffled {n : Nat} (op : Op) (x y : Board n 8 Byte)
    (h : ∀ j, ((List.finRange n).map (x j)).Perm ((List.finRange n).map (y j))) :
    result op x = result op y := by
  simp only [result,expand op]
  rw [op.fuse.transpose (fun i j => place j (x j i)),
    op.fuse.transpose (fun i j => place j (y j i))]
  apply congrArg (op.fuse.gather · _)
  funext j
  simpa only [Fuse.map,Function.comp_def] using op.fuse.perm (place j) (h j)

theorem recovers (op : Op) (n : Nat) : Recovers (result op (n := n)) := by
  refine op.fuse.recovers ?_ place _ _ (expand op) injective
  intro a b c
  cases op
  · exact (BitVec.add_left_inj c).mp
  exact (BitVec.xor_left_inj c).mp

end Accelerando.Words
