import Accelerando.Results.Utf8.Script

namespace Accelerando.Utf8.Hot
open Joint X86 X86.Vex Zen2.Weir

theorem splice (b : Nat) (a c : List Event) :
    Station.core (tape b (a++c)) = Station.core (tape b a) ++ Station.core (tape b c) := by
  simp [Station.core,tape]

theorem codeOnly (b : Nat) (ops : List Op) :
    Station.core (tape b (code ops)) = core ops := by
  simp [Station.core,tape,code,core,tapeOf,project,splitAt,Zen2.Weir.observe,List.flatMap_map]

private def aligned : Op → Bool
  | .load _ a | .memory _ _ _ a => a.disp.toNat%32 == 0
  | _ => false

theorem select {b p : Nat} (fit : p%32 = 0) (ops : List Op) (all : ops.all aligned) :
    Station.core (tape b (Braid.row p ops)) = core ops := by
  have one (a : Addr) (ok : a.disp.toNat%32 = 0) :
      splitAt (.read (p+a.disp.toNat)) = false := by
    unfold splitAt
    simp only [decide_eq_false_iff_not]
    omega
  induction ops with
  | nil => rfl
  | cons op tail ih =>
    rw [List.all_cons,Bool.and_eq_true] at all
    rw [Braid.row,List.map_cons,show ∀ x ys, x::ys = [x]++ys from fun _ _ => rfl,splice]
    rw [show op::tail = [op] ++ tail from rfl,append,← ih all.2]
    congr 1
    cases op <;> simp [aligned] at all
    all_goals
      simp only [Station.core,tape,project,List.flatMap_cons,one _ all.1]
      rfl

theorem block {b p dst : Nat} (fit : p%32 = 0) :
    Station.core (tape b (Guard.blockTo dst p)) = core Guard.test := by
  simp only [Guard.blockTo,Guard.checked,Guard.test,Guard.scan,splice,codeOnly,
    select fit Guard.probe (by decide +kernel),append]
  rfl

theorem lowerTo {p : Nat} (fit : p%32 = 0) (b n dst : Nat) :
    Station.core (tape b (code Guard.entry ++ Guard.marchTo dst p n)) = core (phrase true n) := by
  suffices ∀ p, p%32 = 0 → ∀ first,
      Station.core (tape b (code (prepare first) ++ Guard.marchTo dst p n)) =
      core (phrase first n) from this p fit true
  induction n with
  | zero =>
    intro p h first
    simp [Guard.marchTo,splice,block h,codeOnly,phrase,stem,append]
  | succ n ih =>
    intro p h first
    have low := ih (p+512) (by omega) false
    rw [show code (prepare false) = [] from rfl,List.nil_append] at low
    simp [Guard.marchTo,splice,block h,codeOnly,phrase,stem,append,low]

theorem linked {e t tr n} (proof : mismatch.Closed) (ok : Legal e)
    (hot : Guard.Hot e n) (fit : SysV.Slice.base e%32 = 0)
    (ran : Guard.validator.returns e t tr) (b : Nat) :
    Station.tasks (tape b tr) = Scoreboard.jobs (core (phrase true n)) := by
  rw [(Guard.machine proof).2 ok ran n hot,Station.tasks, Guard.record, Guard.march, lowerTo fit]

end Accelerando.Utf8.Hot
