import Accelerando.Results.Utf8.Homology

namespace Accelerando.Utf8.Motif
open Joint Scoreboard Zen2.Weir X86.Vex
open Station (Receipt Record)

def prefixIO (i : Nat) : Nat → Record Nat
  | 0 => []
  | m+1 => fetch i (4+i) ++ prefixIO (i+1) m

def loopIO (q i : Nat) : Nat → Record Nat
  | 0 => []
  | m+1 => Station.shift (96+i*8) (next i (target q i)) ++ loopIO q (i+1) m

def docket (q : Nat) : Record Nat :=
  prefixIO 0 65 ++ Station.shift 80 first ++ loopIO q 1 (q-1) ++
    Station.shift (108+q*8) (finish (q-1))

private theorem once {xs : Tape} {x : Zen2.Weir.Tile} {log : Record Nat}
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

private theorem loop (b q i n : Nat) (pos : 1 ≤ i) (bound : i+n ≤ q) :
    Receipt (tape b (rounds (b*64) (q*64) (i*64) n))
      (reel turnTile 8 (96+i*8) n) (loopIO q i n) := by
  induction n generalizing i with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [rounds,Nat.min_eq_left (show i*64 ≤ q*64-64 by omega),← Nat.add_mul,
      splice,shiftTurn b q i pos,reel,loopIO,← Nat.succ_mul i 64,
      show 96+i*8+8 = 96+(i+1)*8 by omega]
    have single := (turnPaid.1.rekey (i-1+·) (fun _ => target q i)).delay (96+i*8)
    have hit : (next 1 65).map (Prod.map (Probe.rekey (i-1+·) (fun _ => target q i)) id) =
        next i (target q i) := by
      simp [next,Probe.rekey,Nat.sub_add_cancel pos]
    rw [hit] at single
    exact single.append (ih _ (by omega) (by omega))

private theorem start (b q : Nat) (large : 128 ≤ q) :
    Receipt (tape b (code (Text.entry ++ [Text.direct]) ++ prelude (b*64) (q*64)))
      (reel entryTile 4 0 1 ++ reel hintTile 1 4 65) (prefixIO 0 65) := by
  rw [prelude,if_neg (by omega),← List.append_assoc,← List.append_assoc,splice]
  have eq : tape b (code (Text.entry ++ [Text.direct]) ++ code [Text.size,Text.skip] ++
      code Text.seed) = entry := by
    unfold entry code
    rw [← List.map_append,← List.map_append]
    exact sameCode b _
  rw [eq]
  exact (once entryPaid.1 0 4).append (warm b 0 65)

/-- The complete I/O and core plan from *this trace*, including
    both reads of the repeated predecessor and all clamped hints. -/
theorem actual (b q : Nat) (large : 128 ≤ q) :
    Receipt (tape b (Utf8.direct (b*64) (q*64))) (run q) (docket q) := by
  unfold Utf8.direct body run docket
  rw [← List.append_assoc,← List.append_assoc,← List.append_assoc,splice,splice,splice,
    shiftHead,show (q*64-1)/64 = q-1 by omega,
    show b*64+q*64-64 = (b+(q-1))*64 by omega,shiftExit]
  exact ((((start b q large).append (once openingPaid.1 80 24)).append
    (loop b q 1 (q-1) (by decide) (by omega))).append
    (once (exitPaid.1.rekey (q-1+·) (fun _ => 0)) _ 16))

end Accelerando.Utf8.Motif
