import Accelerando.Results.Utf8.Dual.Relabel
import Accelerando.Results.Utf8.Dual.Strip
import Accelerando.Results.Utf8.Docket

namespace Accelerando.Utf8.Dual
open Joint Scoreboard Zen2.Weir X86.Vex
open Station (Receipt Record shift journal)
open Motif (once)

def secondPhase (q i : Nat) := 61+15*pairs q+(i-(q-56))*8

def docket (q : Nat) :=
  permits ++ shift 24 reads ++ journal (fun i => 46+15*i) (ports q) 0 (pairs q) ++
    journal (secondPhase q) (Motif.row q) (q-56) 56 ++
    shift (521+15*pairs q) (Motif.finish (q-1))

variable {q : Nat}

private theorem main (b i n : Nat) (big : 512 ≤ q) (lt : i+n ≤ pairs q) :
    Receipt (tagged q b (rounds (b*64) (q*64) i n)) (reel pairTile 15 (46+15*i) n)
      (journal (fun j => 46+15*j) (ports q) i n) := by
  induction n generalizing i with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [rounds,append,reel,journal,show 46+15*i+15 = 46+15*(i+1) by omega]
    exact ((turn b big (i:=i) (by omega)).delay _).append (ih _ (by omega))

private theorem home (b : Nat) (big : 512 ≤ q) :
    Receipt (tagged q b (Utf8.rounds (b*64) (q*64) (q*64-3584) 56))
      (reel Motif.turnTile 8 (61+15*pairs q) 56)
      (journal (secondPhase q) (Motif.row q) (q-56) 56) := by
  have serial := (Motif.loop (secondPhase q) b q (q-56) 56
    (by intros; unfold secondPhase; omega) (by omega) (by omega)).rekey (slot q) (slot q)
  have same : (journal (secondPhase q) (Motif.row q) (q-56) 56).map
      (Prod.map (Probe.rekey (slot q) (slot q)) id) =
      journal (secondPhase q) (Motif.row q) (q-56) 56 := by
    refine Station.invariant (fun j h _ => ?_)
    have target : q-57 ≤ Motif.target q j := by unfold Motif.target; split <;> omega
    simp [Motif.row,Motif.next,Probe.rekey,outside big target,
      outside big (k:=j-1) (by omega),outside big (k:=j) (by omega)]
  rw [same,show secondPhase q (q-56) = 61+15*pairs q by unfold secondPhase; omega,
    show (q-56)*64 = q*64-3584 by omega] at serial
  exact serial

private theorem endAt (b : Nat) (big : 512 ≤ q) :
    Receipt (tagged q b (ending (b*64+q*64-64)))
      (reel Motif.exitTile 16 (521+15*pairs q) 1)
      (shift (521+15*pairs q) (Motif.finish (q-1))) := by
  rw [tagged,show b*64+q*64-64 = (b+(q-1))*64 by omega,Motif.shiftExit]
  have h := (Motif.exitPaid.1.rekey (q-1+·) (fun _ => 0)).rekey (slot q) (slot q)
  have same : ((Motif.finish 0).map
      (Prod.map (Probe.rekey (q-1+·) (fun _ => 0)) id)).map
      (Prod.map (Probe.rekey (slot q) (slot q)) id) = Motif.finish (q-1) := by
    simp [Motif.finish,Probe.rekey,outside big (k:=q-1) (by omega)]
  rw [same] at h
  exact once h _ _

theorem prologuePaid (z : Pitch) (b : Nat) (big : 512 ≤ q) :
    Receipt (tagged q b (code entry ++ start (b*64) (q*64) z)) (prologue z)
      (announced z ++ shift 24 reads) := by
  have prep : Receipt (tagged q b (code entry ++ code (point z) ++ exposed (b*64) (seam (q*64)) 0 (z.lead+1)))
      (reel (Dual.prep z) 24 0 1) (announced z) := by
    rw [enter z b big]
    have zero : shift 0 (announced z) = announced z := by cases z <;> rfl
    rw [← zero]
    exact once (prePaid z).1 0 24
  have openAt := once firstPaid.1 24 22
  rw [← warmHead b q] at openAt
  have run := prep.append openAt
  simp only [start,prologue,append,List.append_assoc] at run ⊢
  exact run

def outflow (q : Nat) := journal (secondPhase q) (Motif.row q) (q-56) 56 ++
  shift (521+15*pairs q) (Motif.finish (q-1))

theorem exitPaid (b : Nat) (big : 512 ≤ q) :
    Receipt (tagged q b (resume (b*64) (q*64))) (exit (pairs q)) (outflow q) := by
  have join : Receipt (tagged q b (code reset ++ code [tail]))
      (reel bridgeTile 1 (60+15*pairs q) 1) [] := by
    rw [append,quiet,quiet,← Motif.splice]
    exact once transferPaid.1 _ _
  have run := (join.append (home b big)).append (endAt b big)
  simp only [resume,exit,outflow,append,List.nil_append,List.append_assoc] at run ⊢
  exact run

theorem actual (b : Nat) (big : 512 ≤ q) :
    Receipt (tagged q b (direct (b*64) (q*64))) (strip (pairs q)) (docket q) := by
  have run := ((prologuePaid .h28 b big).append (main b 0 (pairs q) big (by omega))).append
    (exitPaid b big)
  simp only [direct,strip,stage,outflow,docket,count big,append,List.append_assoc] at run ⊢
  exact run

end Accelerando.Utf8.Dual
