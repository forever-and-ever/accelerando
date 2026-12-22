import Accelerando.Results.Utf8.Brake.Lead
import Accelerando.Schedule.Cutover

namespace Accelerando.Utf8.Brake.Squash
open Joint Joint.Scoreboard Zen2 Zen2.Weir X86.Vex
open Dual (pairs tagged)
open Station (Receipt)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def escape := tape 0 (code stop)
def recovery := Station.tile escape [(0,0),(0,1)]

theorem resume : Receipt escape recovery [] ∧ Pattern supply 15 16 0 (empty 0) recovery ∧
    Bounded .front 15 16 recovery := by
  have h : Receipt escape recovery [] ∧ Pattern supply 15 16 0 (empty 0) recovery :=
    Motif.inspect (by decide +kernel)
  exact ⟨h.1,h.2,by decide +kernel⟩

variable (z : Pitch) {b q i k u : Nat}

def front (b q u : Nat) :=
  code Dual.entry ++ Dual.start (b*64) (q*64) z ++ turns z (b*64) (q*64) 0 u

def bailout (q u : Nat) : Score Reg Port where
  tile := Dual.stage z tile u ++ reel recovery 16 (60+15*u) 1
  io := pending z q u
  clock := calendar z q (hinted z q u)
  span := 76+15*u
  age := 15

theorem header (b : Nat) (big : 512 ≤ q) (fits : u ≤ pairs q) :
    Receipt (tagged q b (front z b q u)) (Dual.stage z tile u) (pending z q u) := by
  have h := (Dual.prologuePaid z b big).append (repeated z b 0 u big (by omega))
  simpa only [front,Dual.stage,pending,Dual.append] using h

/-- Even a restart reading the last committed version of every
    register can wait until all older and erased jobs have finished. -/
theorem drained (u : Nat) :
    Done (plan (Dual.stage z tile u)) (60+15*u) ∧
      ∀ a ∈ reel recovery 16 (60+15*u) 1, 60+15*u ≤ a.enter := by
  refine ⟨(Dual.perform z paid.2 u).drain,?_⟩
  intro a h
  simp only [reel,Scoreboard.stretch, List.append_nil,List.mem_map] at h
  obtain ⟨a,_,rfl⟩ := h
  exact Nat.le_add_right ..

theorem abort (b : Nat) (big : 512 ≤ q) (fits : u ≤ pairs q) :
    z.motor.Admitted supply (hinted z q u)
      (tagged q b (front z b q u ++ code stop)) (bailout z q u) 0 := by
  have size := amount z big fits
  have := z.fit
  have := z.bounds
  refine ⟨show z.drain ≤ hinted z q u by unfold Pitch.drain; omega,?_,?_,?_,?_,?_,?_⟩
  · have last := resume.2.1.wind (60+15*u) 1
    rw [show 60+15*u+1*16+0 = 76+15*u by omega] at last
    exact (Dual.perform z paid.2 u).append last (by dsimp [bailout]; omega)
  · rw [Dual.append,Dual.quiet]
    have h := (header z b big fits).append (Motif.once resume.1 (60+15*u) 16)
    simp only [List.append_nil,Station.shift,List.map_nil] at h
    exact h
  · exact ⟨fun _ live => prompt z big fits live live,
      fun _ _ mem _ hit => waiting z big fits mem hit,fun _ no => (Nat.not_lt_zero _ no).elim⟩
  · change gauge z q (hinted z q u) (76+15*u) ≤ hinted z q u*8+z.drain*8
    unfold gauge stretch Pitch.drain
    (repeat' split) <;> omega
  · change ∀ t, t < 76+15*u → gauge z q (hinted z q u) t < hinted z q u*8 ∨
      hinted z q u*8+24 ≤ gauge z q (hinted z q u) t
    intro t _; unfold gauge; (repeat' split) <;> omega
  change ∀ t, t < 76+15*u → gauge z q (hinted z q u) t < z.drain*8 →
    gauge z q (hinted z q u) t < 24
  intro t _; unfold gauge stretch Pitch.drain; (repeat' split) <;> omega

def lines (q k : Nat) := if k < pairs q then hinted z q (k+1) else q

def physical (b q k : Nat) :=
  if k < pairs q then front z b q (k+1) ++ code stop
  else route z (b*64) (q*64) k

def chart (q k : Nat) :=
  if k < pairs q then bailout z q (k+1) else sheet z q k

theorem budget (big : 512 ≤ q) (_fits : k ≤ pairs q) :
    charge z q k ≤ lines z q k ∧ lines z q k ≤ charge z q k+2 ∧ lines z q k ≤ q := by
  unfold lines charge
  split
  · have := amount z (k:=k+1) big (by omega)
    have := hinted_grows z (q:=q) (Nat.le_succ k)
    unfold hinted at *
    omega
  omega

theorem permit (b : Nat) (big : 512 ≤ q) (fits : k ≤ pairs q) :
    z.motor.Admitted supply (lines z q k) (tagged q b (physical z b q k)) (chart z q k)
      (consumed q k) := by
  by_cases h : k < pairs q
  · rw [lines,if_pos h,chart,if_pos h,physical,if_pos h,consumed,if_pos h]
    exact abort z b big h
  rw [lines,if_neg h,chart,if_neg h,physical,if_neg h]
  have a := admit z b big fits
  rw [charge,if_neg h] at a
  exact a

theorem paidHints (big : 512 ≤ q) (fits : k ≤ pairs q) {t : Nat}
    (hit : (.request i,t) ∈ (chart z q k).io) : i < lines z q k := by
  unfold chart at hit
  unfold lines
  split at hit
  · next h => rw [if_pos h]; exact counted z big h hit
  next h =>
    rw [if_neg h]
    exact Nat.lt_of_lt_of_le (billed z big fits hit) (size z big fits).2.2.2

theorem seats (q k : Nat) : Bounded .front 15 (chart z q k).span (chart z q k).tile := by
  unfold chart
  split
  · have run := Dual.retireStage z (t:=tile) (by decide +kernel) (k+1)
    have done := resume.2.2.repeatAt (period:=16) (pad:=0) (60+15*(k+1)) 1
    rw [show 60+15*(k+1)+1*16+0 = 76+15*(k+1) by omega] at done
    exact run.append done (by dsimp [bailout]; omega)
  exact retired z q k

end Accelerando.Utf8.Brake.Squash
