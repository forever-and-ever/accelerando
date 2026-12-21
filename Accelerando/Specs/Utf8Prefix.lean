import Accelerando.Specs.Seven
import Accelerando.Specs.Utf8

namespace Accelerando.Utf8
open Stencil Scan

theorem skipByte {x : Byte} {xs} (plain : x.toNat < 128) :
    Valid (x::xs) ↔ Valid xs := by
  refine ⟨?_,Valid.one plain⟩
  intro valid
  cases valid with
  | one _ rest => exact rest
  | two => omega
  | three lead => unfold Three at lead; omega
  | four lead => unfold Four at lead; omega

theorem strip {m : Memory} {a n : Nat} (ok : Seven m a n) (k : Nat) :
    answer a (n+k) m = answer (a+n) k m := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [show n+1+k = (n+k)+1 by omega,show a+(n+1) = a+1+n by omega]
    have head : (m a).toNat < 128 := ok 0 (by omega)
    have rest : Seven m (a+1) n := ok.within (by omega) (by omega)
    rw [← ih rest]
    have here : block (n+k+1) (fun i => m (a+i)) =
        m a :: block (n+k) (fun i => m (a+1+i)) := by
      simp only [block,List.ofFn_succ,Fin.val_zero,Nat.add_zero,Fin.val_succ,
        Nat.add_assoc,Nat.add_comm 1]
    unfold answer
    simp only [here,skipByte head]

theorem seven {m : Memory} {a n : Nat} (ok : Seven m a n) : answer a n m = 1 := by
  rw [show answer a n m = _ from strip ok 0]
  exact if_pos (by simp [block]; exact .empty)

end Accelerando.Utf8
