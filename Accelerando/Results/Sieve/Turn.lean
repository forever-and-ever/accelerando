import Accelerando.Results.Sieve.Open

namespace Accelerando.Sieve
open AArch64.Stencil
open AArch64 (Memory)

private theorem branch (m : Memory) (p n : Nat) (s : File) :
    Path image m p n 53 s [.again body.length] (if s.carry then 23 else 54) s :=
  Path.one (i := .again body.length) (by decide +kernel) (by decide) trivial

/-- X1 is biased by a full iteration. The last subtraction borrows;
    the next ADD will recover the exact residual byte count. -/
theorem loop (m : Memory) (p n tail : Nat) (small : tail < 192) (wrap : p+n < 2^64)
    (k : Nat) (s : File)
    (count : s.num 1 = 192*k+tail) (lo : p ≤ s.num 5)
    (hi : s.num 5+192*(k+1) ≤ p+n) (aligned : s.num 5%16 = 0) :
    ∃ t, Path image m p n 23 s (List.replicate (k+1) turn).flatten 54 t ∧
      t.num 1 = 2^64+tail-192 ∧ t.num 5 = s.num 5+192*(k+1) ∧
      (Intact t ↔ Intact s ∧ Good m (s.num 5) (192*(k+1))) := by
  induction k generalizing s
  all_goals
    let u := execute m s body
    have bounds : s.num 5 + 192 ≤ p+n := by omega
    have ran := expanded m s p n lo bounds aligned
    have mv := move m s
    have ptr : u.num 5 = s.num 5 + 192 :=
      mv.1.trans (Nat.mod_eq_of_lt (by omega))
    have sub : u.num 1 = (2^64+s.num 1-192)%2^64 := mv.2.1
    have cond : u.carry = true ↔ 192 ≤ s.num 1 := mv.2.2
    have br := branch m p n u
    have signs : Intact u ↔ Intact s ∧ Good m (s.num 5) 192 := reduction _ _
    rw [List.replicate_succ,List.flatten_cons]
  case zero =>
    have out := mt cond.mp (show ¬192 ≤ s.num 1 by omega)
    rw [if_neg out] at br
    refine ⟨u,?_,by omega,ptr,signs⟩
    rw [List.replicate_zero,List.flatten_nil,List.append_nil]
    exact ran.thenDo br
  case succ k ih =>
    have taken : u.carry = true := cond.mpr (by omega)
    rw [if_pos taken] at br
    obtain ⟨t,rest,last,pos,truth⟩ := ih u (by omega) (by omega) (by omega) (by omega)
    refine ⟨t,(ran.thenDo br).thenDo rest,last,by omega,?_⟩
    rw [truth,signs,ptr,show 192*(k+2) = 192+192*(k+1) by omega,chop, and_assoc]

end Accelerando.Sieve
