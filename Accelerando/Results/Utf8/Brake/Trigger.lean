import Accelerando.Results.Utf8.Brake.Squash
import Accelerando.Schedule.Dispatch

namespace Accelerando.Utf8.Brake.Squash
open Joint Joint.Scoreboard Zen2 Zen2.Weir X86.Vex
open Dual (pairs tagged fork)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable (z : Pitch) {b q i k u : Nat}

theorem turns_split (p n i m r : Nat) :
    turns z p n i (m+r) = turns z p n i m ++ turns z p n (i+m) r := by
  induction m generalizing i with
  | zero => simp [turns]
  | succ m ih =>
    rw [Nat.succ_add,turns,turns,ih,List.append_assoc,show i+1+m = i+m.succ by omega]

theorem splice (b q u r : Nat) :
    front z b q (u+r) = front z b q u ++ turns z (b*64) (q*64) u r := by
  simp only [front,turns_split z _ _ 0 u r,Nat.zero_add,List.append_assoc]

theorem stage (u r : Nat) :
    Dual.stage z tile (u+r) = Dual.stage z tile u ++ reel tile 15 (46+15*u) r := by
  rw [Dual.stage,Dispatch.reel_split,Dual.stage,List.append_assoc]

def poll (q i : Nat) := stretch z q (46+15*(i+1))

theorem warning (big : 512 ≤ q) (lt : i < pairs q) :
    poll z q i < hinted z q (i+1)*8 := by
  have := Dual.split big
  have := z.bounds
  have := z.fit
  unfold poll stretch hinted
  omega

theorem room (big : 512 ≤ q) (lt : i < pairs q) (under : i ≤ k) :
    poll z q i < lines z q k*8 := by
  have := warning z big lt
  have := amount z (k:=i+1) big lt
  have := hinted_grows z (q:=q) (i:=i+1) (k:=k+1) (by omega)
  unfold lines; split <;> omega

theorem calendarAt (q k : Nat) :
    (chart z q k).clock = calendar z q (lines z q k) := by
  by_cases h : k < pairs q
  · rw [chart,if_pos h,lines,if_pos h]; rfl
  rw [chart,if_neg h,lines,if_neg h,sheet,charge,if_neg h]

theorem resolution (big : 512 ≤ q) (lt : i < pairs q) (under : i ≤ k) :
    (chart z q k).clock.atTick (46+15*(i+1)) = poll z q i := by
  have := room z big lt under
  rw [calendarAt]
  change gauge z q (lines z q k) _ = _
  unfold poll at *
  rw [gauge,if_neg (by omega),if_pos this]

def history (b q k t : Nat) :=
  Dispatch.record (chart z q k) (tagged q b (physical z b q k)) 8 (lines z q k) t

private theorem after (u r : Nat) :
    Dispatch.After (46+15*u) (reel tile 15 (46+15*u) r ++ Dual.exit (u+r)) := by
  unfold Dual.exit
  refine Dispatch.After.append (Dispatch.After.reel _ _ _ _ _ ?_) <| Dispatch.After.append
    (Dispatch.After.append (Dispatch.After.reel _ _ _ _ _ ?_) (Dispatch.After.reel _ _ _ _ _ ?_)) (Dispatch.After.reel _ _ _ _ _ ?_)
  all_goals omega

theorem indistinguishable (b : Nat) (big : 512 ≤ q) (lt : k < pairs q) {t : Nat}
    (early : t < poll z q k) :
    history z b q k t = history z b q (pairs q) t := by
  let a := pairs q
  let u := k+1
  let r := a-u
  have whole : a = u+r := by unfold r u a; omega
  have long : ¬ a < pairs q := Nat.lt_irrefl _
  have past := header z b big (show u ≤ pairs q from lt)
  have work : (chart z q a).tile = Dual.stage z tile u ++
      (reel tile 15 (46+15*u) r ++ Dual.exit (u+r)) := by
    rw [chart,if_neg long,sheet,strip,endingTile,if_neg long]
    dsimp only
    rw [whole,stage,List.append_assoc]
  have known : physical z b q a = front z b q u ++ (turns z (b*64) (q*64) u r ++
      finish z (b*64) (q*64) a) := by
    rw [physical,if_neg long]
    change front z b q a ++ _ = _
    rw [congrArg (front z b q) whole,splice,List.append_assoc]
  have same := Dispatch.lockstep (t:=t) (u:=poll z q k)
    (Nat.le_of_eq (resolution z big lt (Nat.le_refl _)).symm)
    (Nat.le_of_eq (resolution z big lt (show k ≤ a from Nat.le_of_lt lt)).symm)
  have left := room z big lt (Nat.le_refl _)
  have right := room z big lt (show k ≤ a from Nat.le_of_lt lt)
  change history z b q k t = history z b q a t
  rw [history,history,physical,if_pos lt,known,Dual.append,Dual.append]
  refine Dispatch.common (side:=reel recovery 16 (60+15*u) 1) (cut:=46+15*u) ?_ work ?_ ?_ (after u r)
    (same ?_ early) (by omega) (by omega)
  · rw [chart,if_pos lt]
    rfl
  · simpa only [path,Station.core,List.length_map] using congrArg List.length past.1
  · exact Dispatch.After.reel recovery 16 (60+15*u) _ _ (by omega)
  intro j hj
  have bound : stretch z q j < poll z q k := by unfold poll stretch; omega
  rw [calendarAt,calendarAt]
  change gauge z q _ j = gauge z q _ j
  unfold gauge; (repeat' split) <;> first | rfl | omega

def controller (b q : Nat) (big : 512 ≤ q) : Cutover (Dispatch Reg Port) where
  ordinary := pairs q
  edge := poll z q
  handoff k := lines z q k*8
  history := history z b q
  room _ lt := ⟨Nat.le_of_lt (room z big lt (Nat.le_refl _)),
    Nat.le_of_lt (room z big lt (Nat.le_of_lt lt))⟩
  before _ lt _ := indistinguishable z b big lt

end Accelerando.Utf8.Brake.Squash
