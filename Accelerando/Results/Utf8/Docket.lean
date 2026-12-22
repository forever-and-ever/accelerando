import Accelerando.Results.Utf8.Homology
import Accelerando.Schedule.Journal

namespace Accelerando.Utf8.Motif
open Joint Scoreboard Zen2.Weir X86.Vex
open Station (Receipt Record)

def prefixIO (i : Nat) : Nat → Record Nat
  | 0 => []
  | m+1 => fetch i (4+i) ++ prefixIO (i+1) m

def row (q i : Nat) := next i (target q i)
def loopIO (q : Nat) := Station.journal (fun i => 48+i*8) (row q)

def docket (q : Nat) : Record Nat :=
  prefixIO 0 25 ++ Station.shift 32 first ++ loopIO q 1 (q-1) ++
    Station.shift (60+q*8) (finish (q-1))

theorem once {xs : Tape} {x : Zen2.Weir.Tile} {log : Record Nat}
    (h : Receipt xs x log) (a p : Nat) :
    Receipt xs (reel x p a 1) (Station.shift a log) := by
  rw [reel,reel,List.append_nil]
  exact h.delay a

private theorem warm (b i n : Nat) : Receipt (tape b (prefetch ((b+i)*64) n))
    (reel hintTile 1 (4+i) n) (prefixIO i n) := by
  induction n generalizing i with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [prefetch,splice,shiftHint,reel,prefixIO,
      show (b+i)*64+64 = (b+(i+1))*64 by omega,Nat.add_assoc 4 i]
    exact ((hintPaid.1.rekey id (fun _ => i)).delay _).append (ih _)

theorem loop (time : Nat → Nat) (b q i n : Nat)
    (step : ∀ j, i ≤ j → time j + 8 = time (j+1)) (pos : 1 ≤ i) (bound : i+n ≤ q) :
    Receipt (tape b (rounds (b*64) (q*64) (i*64) n))
      (reel turnTile 8 (time i) n) (Station.journal time (row q) i n) := by
  induction n generalizing i with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [rounds,Nat.min_eq_left (show i*64 ≤ q*64-64 by omega),← Nat.add_mul,
      splice,shiftTurn b q i pos,reel,Station.journal,← Nat.succ_mul i 64,step i (Nat.le_refl _)]
    have single := (turnPaid.1.rekey (i-1+·) (fun _ => target q i)).delay (time i)
    have hit : (next 1 25).map (Prod.map (Probe.rekey (i-1+·) (fun _ => target q i)) id) =
        next i (target q i) := by
      simp [next,Probe.rekey,Nat.sub_add_cancel pos]
    rw [hit] at single
    exact single.append (ih _ (fun j h => step j (by omega)) (by omega) (by omega))

private theorem start (b q : Nat) (large : 80 ≤ q) :
    Receipt (tape b (code (Text.entry ++ [Text.direct]) ++ prelude (b*64) (q*64)))
      (reel entryTile 4 0 1 ++ reel hintTile 1 4 25) (prefixIO 0 25) := by
  rw [prelude,if_neg (by omega),← List.append_assoc,← List.append_assoc,splice]
  have eq : tape b (code (Text.entry ++ [Text.direct]) ++ code [Text.size,Text.skip] ++
      code Text.seed) = entry := by
    unfold entry code
    rw [← List.map_append,← List.map_append]
    exact sameCode b _
  rw [eq]
  exact (once entryPaid.1 0 4).append (warm b 0 25)

/-- The complete I/O and core plan from *this trace*, including
    both reads of the repeated predecessor and all clamped hints. -/
theorem actual (b q : Nat) (large : 80 ≤ q) :
    Receipt (tape b (Utf8.direct (b*64) (q*64))) (run q) (docket q) := by
  unfold Utf8.direct body run docket
  rw [← List.append_assoc,← List.append_assoc,← List.append_assoc,splice,splice,splice,
    shiftHead,show (q*64-1)/64 = q-1 by omega,
    show b*64+q*64-64 = (b+(q-1))*64 by omega,shiftExit]
  exact ((((start b q large).append (once openingPaid.1 32 24)).append
    (loop (fun i => 48+i*8) b q 1 (q-1) (by intros; omega) (by decide) (by omega))).append
    (once (exitPaid.1.rekey (q-1+·) (fun _ => 0)) _ 16))

end Accelerando.Utf8.Motif
