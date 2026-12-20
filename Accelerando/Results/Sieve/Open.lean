import Accelerando.Results.Sieve.March
import Accelerando.Specs.LongAscii

namespace Accelerando.Sieve
open AArch64.Stencil
open AArch64 (Memory)

def borders (q : Slice) (m : Memory) :=
  Good m q.p (q.head+96) ∧ Good m q.terminal q.last

structure Begun (q : Slice) (m : Memory) (s : File) : Prop where
  cursor : s.num 5 = q.cursor
  count : s.num 1 = 192*(q.turns-1)+q.tail
  signs : Intact s ↔ borders q m

private theorem six (m : Memory) (a : Nat) : Good m a 96 ↔ Good m a 64 ∧ Good m (a+64) 32 :=
  chop m a 64 32

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem beginScan (q : Slice) (m : Memory) (s : File) (base : s.num 0 = q.p) (size : s.num 1 = q.n) :
    Path image m q.p q.n 0 s entry 23 (execute m s entry) ∧ Begun q m (execute m s entry) := by
  have whole := q.layout
  have := q.positive
  have := q.valid
  have := q.full
  have := q.residue
  have addr := q.extent
  have cursor : q.cursor = q.p+q.head+96 := rfl
  have tail : q.tail = 16*q.rest+q.last-1 := rfl
  have ending : q.terminal = q.cursor+192*q.turns+16*q.rest := rfl
  have A : q.p/16*16 % 2^64 = q.p/16*16 := Nat.mod_eq_of_lt (by omega)
  have B : (q.p/16*16 + 16)%2^64 = q.p+q.head := by unfold Slice.head; omega
  have C : (2^64+(q.p+q.head)-q.p)%2^64 = q.head := by omega
  have D : (2^64+q.n-q.head)%2^64 = q.n-q.head := by omega
  have E : (2^64+(q.n-q.head)-97)%2^64 = 192*q.turns+q.tail := by omega
  have F : (192*q.turns+q.tail)%16 = q.tail%16 := by omega
  have G : q.tail%16%2^64 = q.tail%16 := by omega
  have H : (q.tail%16+1)%2^64 = q.last := by omega
  have I : (q.p+q.head+96)%2^64 = q.cursor := by omega
  have J : (192*q.turns+q.tail)/16*16%2^64 = 192*q.turns+16*q.rest := by omega
  have K : (q.cursor + (192*q.turns+16*q.rest))%2^64 = q.terminal := by omega
  have L : (2^64+(192*q.turns+q.tail)-192)%2^64 = 192*(q.turns-1)+q.tail := by omega
  have len : min 16 q.head = q.head := by omega
  have final : min 16 q.last = q.last := by omega
  have ok : Safe m q.p q.n s entry ∧ Begun q m (execute m s entry) := by
    constructor
    · simp +decide only [entry,Safe,reader,ISA.Cursor.Safe,permits,step,File.setX,File.setP,File.setV,File.num,
        BitVec.toNat_ofNat,show (s.x 0).toNat = q.p from base,show (s.x 1).toNat = q.n from size,
        A,B,C,D,E,F,G,H,I,J,K,len,final,ite_false,ite_true,true_and,and_true,Option.some.injEq]
      unfold inside
      have : q.head = 16-q.p%16 := rfl
      have : q.last = 1+(q.p+q.n-1)%16 := rfl
      repeat' first | omega | constructor
    refine ⟨?_,?_,?_⟩
    all_goals
      simp +decide only [entry,execute,Intact,List.foldl_cons,List.foldl_nil,step,File.setX,
        File.setP,File.setV,File.num,BitVec.toNat_ofNat,show (s.x 0).toNat = q.p from base,
        show (s.x 1).toNat = q.n from size,A,B,C,D,E,F,G,H,I,J,K,L,len,final,
        ite_false,ite_true,Option.getD_some]
    have ok : quiet 0 := rfl
    rw [borders,chop m q.p q.head 96,six]
    simp only [ok,true_and,clean_load m _ _ (show q.head ≤ 16 by omega),
      clean_load m _ _ (show q.last ≤ 16 by omega),clean_load m _ 16 (by decide),fourfold,
      twice,Nat.add_assoc,Nat.reduceAdd,Nat.reduceMul,Nat.add_zero]
    grind only
  exact ⟨Linear.run (by decide +kernel) ok.1,ok.2⟩

end Accelerando.Sieve
