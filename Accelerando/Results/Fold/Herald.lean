import Accelerando.Results.Fold.Flight
import Accelerando.Models.V3.Herald

namespace Accelerando.Fold
open AArch64 V3.Anvil Words

theorem Translate.constant {A : Type} {n : Nat} (hint : A)
    (xs : List Harvest.Insn) (x y : V3.Scalar.Input n) (i : Nat)
    (s : Anvil.Terms n 8 Byte Word A) :
    (Anvil.lower (express hint n xs) i s).output x =
      (Anvil.lower (express hint n xs) i s).output y := by
  induction xs generalizing i s with
  | nil => rfl
  | cons inst _ ih => cases inst <;> exact ih _ _

namespace Hedge
variable {op : Op} {h a b k i u v : Nat} {rake brace : List Nat}

def Predicted (op : Op) (h a b u v : Nat) :=
  ∃ (S : Type) (p : Player S h) (initial : Anvil.File S) (answer : S → Word),
    (∀ x, answer (Anvil.run x p initial).value = result op x) ∧
    Forecast p initial a b 4 u ∧ Forecast p initial a b 3 v

theorem straight {xs : List Harvest.Insn}
    (ok : ∀ x, Arrival .ports k
      (Anvil.run x (Translate.branch 16 true xs) Tile.caller.x).path i) (period : i ≤ u) :
    Forecast (Translate.entry (0 : Fin (h+1)) 16 true xs) Tile.caller.x a b k u := by
  let p := Translate.entry (0 : Fin (h+1)) 16 true xs
  let s : Anvil.Terms 16 8 Byte Word (Fin (h+1)) := Spur.Expr.lit ∘ Tile.caller.x
  refine ⟨Joint.Herald.fixed _ _ ((Anvil.compile p Tile.caller.x).output (fun _ _ => 0)),
    fun x => ⟨?_,?_⟩⟩
  · exact Translate.constant 0 xs (fun _ _ => 0) x 1 s
  rw [(Translate.control _ xs x Tile.caller.x).1]
  exact (ok x).oracle.later period

theorem Frontier.prediction (win : Frontier op rake brace)
    (gap : 2^(a+6*b)*(h+1)^14 < 256^8) :
    ∀ u v, Predicted op h a b u v ↔ (10 ≤ u ∧ 12 ≤ v) ∨ (11 ≤ u ∧ 11 ≤ v) := by
  intro u v
  constructor
  · rintro ⟨_,p,r,out,ok,four,three⟩
    have := blind (recovers op 16) gap out ok four three
    unfold pair at this
    omega
  have winner {i j} {bytes : List Nat} (paid : Enters op bytes i j)
      (fast : i ≤ u) (slow : j ≤ v) : Predicted op h a b u v := by
    obtain ⟨xs,_,all⟩ := paid
    refine ⟨Word,Translate.entry 0 16 true xs,Tile.caller.x,id,?_,
      straight (fun x => (all x).2.1) fast,straight (fun x => (all x).2.2) slow⟩
    intro x
    rw [(Translate.control _ xs x Tile.caller.x).1]
    exact (all x).1
  rintro (⟨x,y⟩|⟨x,y⟩)
  · exact winner (win.left.transported false) x y
  exact winner (win.right.transported false) x y

theorem Frontier.unbounded (win : Frontier op rake brace) :
    (∀ u v, Predicted op 7 3 3 u v ↔ (10 ≤ u ∧ 12 ≤ v) ∨ (11 ≤ u ∧ 11 ≤ v)) ∧
    (∀ u v, Predicted op 1 31 3 u v ↔ (10 ≤ u ∧ 12 ≤ v) ∨ (11 ≤ u ∧ 11 ≤ v)) :=
  ⟨win.prediction (by decide +kernel),win.prediction (by decide +kernel)⟩

end Hedge
end Accelerando.Fold
