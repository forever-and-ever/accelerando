import Accelerando.ISA.AArch64.Signs
import Accelerando.Results.Sieve.Kernel

namespace Accelerando.Sieve
open AArch64.Stencil
open AArch64 (Memory)

/-- No information about which lane failed is needed, even across
    changes of register class or accumulator order. -/
def Intact (s : File) :=
  quiet (s.x 2) ∧ quiet (s.x 3) ∧
  clean (s.v 0) ∧ clean (s.v 1) ∧ clean (s.v 2) ∧ clean (s.v 3) ∧
  clean (s.v 4) ∧ clean (s.v 5) ∧ clean (s.v 6) ∧ clean (s.v 7)

theorem pairGood (m : Memory) (a : Nat) : Good m a 16 ↔ Good m a 8 ∧ Good m (a+8) 8 :=
  chop m a 8 8

theorem twice (m : Memory) (a : Nat) : Good m a 32 ↔ Good m a 16 ∧ Good m (a+16) 16 :=
  chop m a 16 16

theorem fourfold (m : Memory) (a : Nat) : Good m a 64 ↔ Good m a 32 ∧ Good m (a+32) 32 :=
  chop m a 32 32

theorem eightfold (m : Memory) (a : Nat) : Good m a 128 ↔ Good m a 64 ∧ Good m (a+64) 64 :=
  chop m a 64 64

theorem dozen (m : Memory) (a : Nat) : Good m a 192 ↔ Good m a 128 ∧ Good m (a+128) 64 :=
  chop m a 128 64

set_option maxRecDepth 4096
variable (m : Memory) (s : File)

set_option maxHeartbeats 1600000 in
theorem reduction :
    Intact (execute m s body) ↔ Intact s ∧ Good m (s.num 5) 192 := by
  simp +decide only [Intact,execute,body,triple,List.cons_append,List.nil_append,
    List.foldl_cons,List.foldl_nil,step,File.num,File.setX,File.setV,Nat.reduceAdd,Nat.reduceMul,
    Nat.reduceMod,ite_false,ite_true,combine,pair,quiet_load,
    clean_load _ _ 16 (by decide),dozen,eightfold,fourfold,twice,pairGood,
    Nat.add_assoc,Nat.add_zero]
  grind only

theorem full {p n a k : Nat} (lo : p ≤ a) (hi : a+k ≤ p+n) (aligned : a%16 = 0)
    {i : Nat} (off : i%16 = 0) (endAt : i+16 ≤ k) : inside p n (a+i) 16 := by
  unfold inside
  omega

set_option maxHeartbeats 1200000 in
theorem safe_turn (p n : Nat) (lo : p ≤ s.num 5) (hi : s.num 5 + 192 ≤ p+n)
    (aligned : s.num 5 % 16 = 0) : Safe m p n s body := by
  have charge := @full p n (s.num 5) 192 lo hi aligned
  simp +decide only [body,triple,List.cons_append,List.nil_append,Safe,reader,ISA.Cursor.Safe,permits,
    step,File.num,File.setX,File.setV,Nat.reduceAdd,Nat.reduceMul,Nat.reduceMod,
    ite_false,ite_true,true_and,and_true]
  repeat' first | apply charge <;> decide | constructor

set_option maxHeartbeats 1200000 in
theorem move :
    let t := execute m s body
    t.num 5 = (s.num 5 + 192) % 2^64 ∧ t.num 1 = (2^64+s.num 1-192) % 2^64 ∧
      (t.carry = true ↔ 192 ≤ s.num 1) := by
  simp +decide only [execute,body,triple,List.cons_append,List.nil_append,
    List.foldl_cons,List.foldl_nil,step,File.num,File.setX,File.setV,Nat.reduceAdd,Nat.reduceMul,
    Nat.reduceMod,ite_false,ite_true,BitVec.toNat_ofNat,decide_eq_true_eq,true_and]

theorem expanded (p n : Nat) :
    (p ≤ s.num 5 → s.num 5 + 192 ≤ p+n → s.num 5 % 16 = 0 →
      Path image m p n 23 s body 53 (execute m s body)) := by
  intro lo hi aligned
  exact Linear.run (by decide +kernel) (safe_turn m s p n lo hi aligned)

end Accelerando.Sieve
