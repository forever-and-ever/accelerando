import Accelerando.Results.Utf8.Brake.Tiles
import Accelerando.Results.Utf8.Dual.Docket

namespace Accelerando.Utf8.Brake
open Joint Joint.Scoreboard Zen2 Zen2.Weir X86.Vex
open Dual (pairs slot x y fork tagged append quiet third fourth loop)
open Station (Receipt journal shift)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def ports (q i : Nat) := probes (slot q i) (slot q (i+1))
  (slot q (fork q+i-1)) (slot q (fork q+i)) (slot q (x q i)) (slot q (y q i))

theorem labels (a b c d x y : Nat) :
    Receipt (issue a b c d x y) tile (probes a b c d x y) := by
  let f := fun k : Nat => match k with | 0 => a | 1 => b | 2 => c | _ => d
  let g := fun k : Nat => if k = 0 then x else y
  exact paid.1.rekey f g

variable {q i k : Nat}

private theorem send (b j : Nat) (lt : i < j) :
    tagged q b (group (b*64+Dual.low i) (j*64-Dual.low i) left) =
    leftOps.map (Dual.wing (slot q i) (slot q (i+1)) (slot q j)) := by
  have a := Motif.slide b i 64 (j*64-Dual.low i) 0 j left (by decide +kernel)
    (by intro _ _; unfold Dual.low; omega)
  rw [tagged,show b*64+Dual.low i = (b+i)*64+64 by unfold Dual.low; omega,a]
  rfl

theorem turnPaid (b : Nat) (big : 512 ≤ q) (lt : i < pairs q) :
    Receipt (tagged q b (record (b*64) (q*64) i)) tile (ports q i) := by
  have := Dual.split big
  have xok : i < x q i := by unfold x; split <;> omega
  have yok : fork q+i ≤ y q i := by unfold y; split <;> omega
  obtain ⟨u,v⟩ := Dual.locations big i
  rw [record,u,v,List.append_assoc _ _ (group _ 0 fourth),append,append,append,
    quiet,send _ _ xok,Dual.right _ _ _ _ (by omega) yok big,quiet]
  exact labels ..

private theorem main (b i n : Nat) (big : 512 ≤ q) (lt : i+n ≤ pairs q) :
    Receipt (tagged q b (turns (b*64) (q*64) i n)) (reel tile 15 (46+15*i) n)
      (journal (fun j => 46+15*j) (ports q) i n) := by
  induction n generalizing i with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [turns,append,reel,journal,show 46+15*i+15 = 46+15*(i+1) by omega]
    exact ((turnPaid b big (i:=i) (by omega)).delay _).append (ih _ (by omega))

def endingTile (q k : Nat) :=
  if k < pairs q then reel quit 16 (60+15*k) 1 else Dual.exit k

def strip (q k : Nat) := Dual.stage tile k ++ endingTile q k

def span (q k : Nat) := if k < pairs q then 76+15*k else Dual.span k

def suffix (q k : Nat) := if k < pairs q then [] else Dual.outflow q

def docket (q k : Nat) :=
  Dual.permits ++ shift 24 Dual.reads ++ journal (fun i => 46+15*i) (ports q) 0 k ++
    suffix q k

theorem actual (b : Nat) (big : 512 ≤ q) (fits : k ≤ pairs q) :
    Receipt (tagged q b (route (b*64) (q*64) k)) (strip q k) (docket q k) := by
  have last : Receipt (tagged q b (finish (b*64) (q*64) k)) (endingTile q k) (suffix q k) := by
    rw [finish,Dual.count big,endingTile,suffix]
    split
    · rw [append,quiet,quiet,← Motif.splice]
      exact Motif.once quitPaid.1 _ _
    rw [show k = pairs q by omega]
    exact Dual.exitPaid b big
  have pay := ((Dual.prologuePaid b big).append (main b 0 k big (by omega))).append last
  simpa only [route,strip,Dual.stage,docket,append] using pay

theorem placed (q k : Nat) : Strip supply 15 0 (span q k) (strip q k) := by
  have prefixPaid := Dual.perform paid.2 k
  rw [strip,span,endingTile]
  split
  · have done := quitPaid.2.wind (60+15*k) 1
    rw [show 60+15*k+1*16+0 = 76+15*k by omega] at done
    exact prefixPaid.append done (by omega)
  exact prefixPaid.append (Dual.leave k) (by unfold Dual.span; omega)

theorem retired (q k : Nat) : Bounded .front 15 (span q k) (strip q k) := by
  have run := Dual.retireStage (t:=tile) (by decide +kernel) k
  rw [strip,span,endingTile]
  split
  · have last : Bounded .front 15 (16+0) quit := by decide +kernel
    have done := last.repeatAt (60+15*k) 1
    rw [show 60+15*k+1*16+0 = 76+15*k by omega] at done
    exact run.append done (by omega)
  exact run.append (Dual.retireExit k) (by unfold Dual.span; omega)

end Accelerando.Utf8.Brake
