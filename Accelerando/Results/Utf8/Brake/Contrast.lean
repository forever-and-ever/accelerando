import Accelerando.Results.Utf8.Brake.Leash

namespace Accelerando.Utf8.Brake.Fence
open Joint Joint.Scoreboard Zen2 X86.SysV
open Brake.Squash (Flight physical predicted lines)
open Fresh (uniform)

variable (z : Pitch) {b q d : Nat} {s : Sluice} {v : Pacer z.gear s}
  {e : Slice.Entry} {x : Fresh.Data}

/-- The lower-bound relaxation includes the paid one-call schedule,
    using its own reservations and instruction stamps. -/
theorem admitted (flight : Flight z v (uniform b) (uniform q) (fun _ => x) 1 d)
    (yes : answer (b*64) (q*64) x = 1) :
    Nonempty (Timed (predicted z b q) b q 150 s.transit d) := by
  have big : 512 ≤ q := flight.big 0
  have endAt := clear big yes
  let events := physical z b q (cutAt b q x)
  have same : events = predicted z b q := by
    unfold events physical
    rw [endAt,if_neg (Nat.lt_irrefl _)]
    rfl
  rw [← same]
  have auth := Squash.permit z b big (bound b x big)
  have decoded := Weir.synopsisOf b events
  have pathOk := auth.receipt.1
  simp only [Dual.tagged,Station.core,List.map_map,Function.comp_def,Station.relabel] at pathOk
  let issue := Squash.launch z v (uniform b) (uniform q) (fun _ => x)
  have active (j : Nat) (hj : j < q) :
      Dual.slot q j < lines z q (cutAt b q x) := by
    rw [endAt,lines,if_neg (Nat.lt_irrefl _)]
    exact (Dual.rank big hj).1
  have one := Nat.zero_lt_one
  have log := flight.paid.link 0 one
  dsimp only at log
  rw [flight.space.same 0 one] at log
  refine Caption.collapse (Weir.caption b) (Weir.tape b events) (send:=fun j => issue (0,j))
    pathOk decoded.1 decoded.2 auth.core.order (flight.space.trial 0 one) ?_ ?_ ?_ ?_
  · intro t
    have free := flight.space.occupied t
    simp only [List.range_one,demand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero] at free
    exact free
  · intro j hj
    exact flight.paid.ledger.paid.done (0,j) ⟨one,active _ hj⟩
  · exact fun j hj => log.1 j (active _ hj)
  exact fun ls t mem j hj => (log.2.1 ls t mem j hj).2

theorem actual (proof : mismatch.Closed) (host : Fresh.Layout b q e) (big : 512 ≤ q)
    (yes : answer (b*64) (q*64) e.data = 1) {t tr} (run : (validator z).returns e t tr) :
    tr = predicted z b q := by
  obtain ⟨ok,ptr,len⟩ := host
  obtain ⟨k,stop,trace⟩ := (machine z proof).2 ok run (by omega)
  rw [ptr,len] at stop
  rw [trace,ptr,len,stop.unique (checked b e.data big),clear big yes]
  rfl

open Brake.Squash.Candidate

def clock (z : Pitch) := Pacer.eager z.gear service

def Once (b q : Nat) (x : Fresh.Data) (d : Nat) :=
  Flight z (clock z) (uniform b) (uniform q) (fun _ => x) 1 d

/-- A realizable long-lead schedule beats *every* short-lead
    explicit-hint schedule on this one service hypothesis. -/
theorem reversal (proof : mismatch.Closed) (host : Fresh.Layout b q e)
    (big : 4096 ≤ q) (yes : answer (b*64) (q*64) e.data = 1) :
    ∃ fast slow,
      Once .h28 b q e.data fast ∧ Once .h12 b q e.data slow ∧
      Nonempty (Timed (predicted .h28 b q) b q 150 320 fast) ∧
      Nonempty (Timed (predicted .h12 b q) b q 150 320 slow) ∧
      ∀ t tr, (validator .h12).returns e t tr →
        (∀ d, Timed tr b q 150 320 d → 11*fast < 10*d) ∧
        (∀ d, Timed tr b q 224 320 d → 21*fast < 20*d) := by
  have enough : 512 ≤ q := by omega
  have good := Squash.serial .h28 proof (clock .h28) enough host e.data
  have bad := Squash.serial .h12 proof (clock .h12) enough host e.data
  refine ⟨_,_,good,bad,admitted _ good yes,admitted _ bad yes,?_⟩
  have upper : Squash.time .h28 (clock .h28) b q e.data ≤ (q+52)*10 := by
    have h := Squash.response .h28 (b:=b) (q:=q) charges.2.2.1 e.data
    rw [Squash.spent,clear enough yes,lines,if_neg (Nat.lt_irrefl _),show price.channels = 1 by rfl,
      Nat.mul_one] at h
    exact h
  intro t tr run
  rw [actual _ proof host enough yes run]
  exact ⟨fun _ sched => Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ upper) (short big sched),
    fun _ sched => Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ upper) (wider big sched)⟩

end Accelerando.Utf8.Brake.Fence
