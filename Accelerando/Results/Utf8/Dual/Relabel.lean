import Accelerando.Results.Utf8.Dual.Tiles
import Accelerando.Results.Utf8.Homology

namespace Accelerando.Utf8.Dual
open Joint Zen2.Weir X86.Vex
open Motif (splice sameCode slide bare)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- Rename keys, never core operations. -/
def tagged (q b : Nat) (es : List Event) :=
  (tape b es).map (Station.relabel (slot q) (slot q))

theorem append (q b : Nat) (es fs : List Event) :
    tagged q b (es++fs) = tagged q b es ++ tagged q b fs := by
  rw [tagged,splice,List.map_append]; rfl

theorem quiet (q b : Nat) (ops : List Op) : tagged q b (code ops) = tape 0 (code ops) := by
  rw [tagged,sameCode,bare]

variable {q i : Nat}

theorem expose (b : Nat) (big : 512 ≤ q) (i m : Nat) (limit : i+m ≤ 29) :
    tagged q b (exposed (b*64) (seam (q*64)) i m) = invite i m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    have := Dual.split big
    have left : slot q ((b*64+64*i)/64-b) = 2*i := by
      unfold slot; dsimp only; (repeat' split) <;> omega
    have right : slot q ((b*64+seam (q*64)+64*i-64)/64-b) = 2*i+1 := by
      rw [middle big]
      unfold slot; dsimp only; (repeat' split) <;> omega
    rw [exposed,invite]
    let a := Op.hint {base := 7,disp := 64*(i : Int)}
    let c := Op.hint {base := 1,disp := 64*(i : Int)-64}
    change decode a false (.request (slot q ((b*64+64*i)/64-b))) ++
      (decode c false (.request (slot q ((b*64+seam (q*64)+64*i-64)/64-b))) ++
      tagged q b (exposed (b*64) (seam (q*64)) (i+1) m)) = _
    rw [left,right,ih (i+1) (by omega),List.append_assoc]

theorem enter (z : Pitch) (b : Nat) (big : 512 ≤ q) :
    tagged q b (code entry ++ code (point z) ++ exposed (b*64) (seam (q*64)) 0 (z.lead+1)) = frontAt z := by
  rw [append,append,quiet,quiet,expose b big _ _ (by have := z.bounds; omega),frontAt,splice]

theorem warmHead (b q : Nat) :
    tagged q b (code Text.tables ++ group (b*64) 0 head) = initial := by
  have m := slide b 0 0 0 0 0 head (by decide +kernel) (by intro _ _; omega)
  simp only [Nat.add_zero] at m
  have eq : tagged q b (group (b*64) 0 head) = tape 0 (group 0 0 head) := by
    rw [tagged,m]; rfl
  rw [append,quiet,eq,initial,splice]

def ports (q i : Nat) := probes (slot q i) (slot q (i+1))
  (slot q (fork q+i-1)) (slot q (fork q+i)) (slot q (x q i)) (slot q (y q i))

theorem labels (a b c d x y : Nat) :
    Station.Receipt (issue a b c d x y) pairTile (probes a b c d x y) := by
  let f := fun k : Nat => match k with | 0 => a | 1 => b | 2 => c | _ => d
  let g := fun k : Nat => if k = 0 then x else y
  exact pairPaid.1.rekey f g

private theorem left (b q i j : Nat) (lt : i < j) :
    tagged q b (group (b*64+low i) 0 first ++
      group (b*64+low i) (j*64-low i) second) =
    leftOps.map (wing (slot q i) (slot q (i+1)) (slot q j)) := by
  have a := slide b i 64 0 0 (i+1) first (by decide +kernel) (by intro _ _; omega)
  have c := slide b i 64 (j*64-low i) 0 j second (by decide +kernel)
    (by intro _ _; unfold low; omega)
  rw [tagged,show b*64+low i = (b+i)*64+64 by unfold low; omega,splice,a,c]
  rfl

theorem right (b q i j : Nat) (lo : 1 ≤ fork q+i) (lt : fork q+i ≤ j)
    (big : 512 ≤ q) :
    tagged q b (group (b*64+high (q*64) i) (j*64-high (q*64) i) third ++
      group (b*64+high (q*64) i) 0 fourth) =
    rightOps.map (wing (slot q (fork q+i-1)) (slot q (fork q+i)) (slot q j)) := by
  let k := fork q+i-1
  have endAt : high (q*64) i = (fork q+i)*64 := by rw [high,middle big]; omega
  have a := slide b k 64 (j*64-high (q*64) i) 0 j third (by decide +kernel)
    (by intro _ _; unfold k; omega)
  have c := slide b k 64 0 0 (k+1) fourth (by decide +kernel) (by intro _ _; omega)
  rw [tagged,show b*64+high (q*64) i = (b+k)*64+64 by unfold k; omega,splice,a,c]
  have eq : fork q+i = k+1 := by unfold k; omega
  have same : slot q (fork q+i) = slot q (k+1) := congrArg (slot q) eq
  rw [same]
  rfl

theorem turn (b : Nat) (big : 512 ≤ q) (lt : i < pairs q) :
    Station.Receipt (tagged q b (record (b*64) (q*64) i)) pairTile (ports q i) := by
  have := Dual.split big
  have xok : i < x q i := by unfold x; split <;> omega
  have yok : fork q+i ≤ y q i := by unfold y; split <;> omega
  obtain ⟨u,v⟩ := locations big i
  rw [record,u,v,List.append_assoc _ _ (group _ 0 fourth),append,append,
    left _ _ _ _ xok,right _ _ _ _ (by omega) yok big,quiet]
  exact labels ..

end Accelerando.Utf8.Dual
