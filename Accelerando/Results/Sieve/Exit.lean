import Accelerando.Results.Sieve.Taper

namespace Accelerando.Sieve
open AArch64.Stencil
open AArch64 (Memory)

private theorem finish (m : Memory) (p n : Nat) (s : File) :
    let t := execute m s reduce
    Path image m p n 92 s reduce 105 t ∧
      (t.x 0 = 1 ↔ Intact s) ∧ (t.x 0 = 0 ↔ ¬Intact s) := by
  refine ⟨Linear.run (by decide +kernel) ?_,?_⟩
  · simp [Safe,reader,ISA.Cursor.Safe,reduce,permits,step,File.setX,File.setV,File.setP]
  have merge : (s.x 2 ||| s.x 3) &&& mask = 0#64 ↔ quiet (s.x 2) ∧ quiet (s.x 3) :=
    pair _ _
  simp [Intact,execute,reduce,step,File.setX,File.setV,File.setP,combine,clean_iff,
    merge]
  grind only

def answer (m : Memory) (a n : Nat) : AArch64.AAPCS64.Word :=
  if Scan.ascii a n m then 1 else 0

theorem close (q : Slice) (s : File) (m : Memory)
    (x : s.num 1 = 2^64+q.tail-192) (y : s.num 5 = q.cursor+192*q.turns)
    (truth : Intact s ↔ borders q m ∧ Good m q.cursor (192*q.turns)) :
    ∃ t, Path image m q.p q.n 54 s
      ([.add 1 1 192] ++
       (testBit 7 eight :: if keep q.rest 7 then eight else []) ++
       (testBit 6 four :: if keep q.rest 6 then four else []) ++
       (testBit 5 two :: if keep q.rest 5 then two else []) ++
       (testBit 4 one :: if keep q.rest 4 then one else []) ++ reduce) 105 t ∧
      t.x 0 = answer m q.p q.n := by
  let u := step m s (.add 1 1 192)
  have a : Path image m q.p q.n 54 s [.add 1 1 192] 55 u :=
    Path.one (by decide +kernel) (by decide) trivial
  have b : u.num 1 = q.tail := by
    change (BitVec.ofNat 64 (s.num 1 + 192)).toNat = _
    rw [BitVec.toNat_ofNat]
    have := q.residue
    omega
  have c : u.num 5 = q.cursor+192*q.turns := y
  have extent : q.cursor+192*q.turns+16*q.rest+q.last = q.p+q.n := q.extent
  have first : q.cursor = q.p + q.head + 96 := rfl
  have aligned : q.head = 16 - q.p%16 := rfl
  obtain ⟨v,segment,ok⟩ := tailPath m q.p q.n q.valid u (by omega) (by omega) (by omega)
    (b ▸ q.residue.2.1 : u.num 1/16 = q.rest) q.small
  have complete : Intact v ↔ Good m q.p q.n := by
    have same : Intact u ↔ Intact s := Iff.rfl
    rw [ok,same,truth,c,borders]
    have layout : q.n = q.head+96 + 192*q.turns + 16*q.rest + q.last := q.layout
    rw [layout,chop m q.p _ q.last,chop m q.p _ (16*q.rest),chop m q.p _ (192*q.turns)]
    simp only [Slice.terminal,Slice.cursor,Nat.add_assoc]
    grind only
  obtain ⟨endAt,yes,no⟩ := finish m q.p q.n v
  refine ⟨_,(a.thenDo segment).thenDo endAt,?_⟩
  unfold answer
  split
  · next h => exact yes.mpr (complete.mpr ((good_iff ..).mp h))
  next h => exact no.mpr fun hv => h ((good_iff ..).mpr (complete.mp hv))

end Accelerando.Sieve
