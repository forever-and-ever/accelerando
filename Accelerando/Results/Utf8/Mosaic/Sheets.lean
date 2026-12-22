import Accelerando.Results.Utf8.Mosaic.Sketch

namespace Accelerando.Utf8.Mosaic
open Joint Joint.Scoreboard X86 X86.Vex Zen2 Zen2.Weir

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

/-- A core price with the byte envelope for admission to the buffer. -/
structure Sheet (lo hi : Nat) (tr : List Event) (price : Nat) : Prop where
  hull : Scope lo hi tr
  fare : ∀ b, Cost (Station.core (tape b tr)) price

variable {lo hi a b p k n q i j : Nat} {tr ys : List Event}

theorem Sheet.code {ops} (c : Cost (canopy true ops) i) :
    Sheet lo hi (code ops) i := ⟨dry _,fun _ => paidCode c⟩

theorem Sheet.append (l : Sheet lo hi tr i) (r : Sheet lo hi ys j) :
    Sheet lo hi (tr++ys) (i+j) := ⟨l.hull.join r.hull,fun _ => join (l.fare _) (r.fare _)⟩

theorem Sheet.extend (h : Sheet lo hi tr i) (lower : a ≤ lo) (upper : hi ≤ b) (slow : i ≤ j) :
    Sheet a b tr j :=
  ⟨h.hull.widen lower upper,fun b => (h.fare b).raise slow⟩

private theorem blockRange (a : Nat) : Scope a (a+512) (Guard.checked a) := by
  rw [Guard.checked,braid]
  exact (strip (pre:=0) _ (by decide)).join (dry _)

theorem endGuard (p : Nat) : Sheet p (p+512) (landing p) 29 := by
  refine ⟨((blockRange p).join (dry _)).join (dry _),fun b => reserveCost Price.yesPaid ?_⟩
  simpa only [Mask,Price.yes,landing,Guard.blockTo,Guard.checked,braid,List.map_append,groupMap]
    using maskAll (b:=b) (landing p)

theorem turnGuard (p : Nat) : Sheet p (p+512) (bend p) 29 := by
  refine ⟨(spanScope p).join (dry _),fun b => reserveCost Price.shiftPaid ?_⟩
  simpa only [Mask,Price.shift,bend,span,Guard.blockTo,Guard.checked,braid,List.map_append,groupMap]
    using maskAll (b:=b) (bend p)

theorem hitGuard (p : Nat) : Sheet p (p+512) (spark p) 29 := by
  refine ⟨(blockRange p).join (dry _),fun b => reserveCost Price.alarmPaid ?_⟩
  simpa only [Mask,Price.alarm,spark,Guard.checked,braid,List.map_append,groupMap]
    using maskAll (b:=b) (spark p)

private theorem paintRange (p : Nat) : Scope (p-3) (p+256) (paid p) :=
  (strip _ (by decide +kernel)).join (dry _)

theorem leading (p : Nat) : Sheet p (p+320) (header p) 67 := by
  refine ⟨?_,fun b => reserveCost Price.headPaid ?_⟩
  · have small : Scope p (p+64) (group p 0 seed) := strip (pre:=0) _ (by decide)
    exact ((dry _).join (((dry _).join (small.widen (by omega) (by omega))).join (dry _))).join
      ((paintRange _).widen (by omega) (by omega))
  simpa only [Mask,Price.head,header,prep,paid,List.map_append,groupMap]
    using maskAll (b:=b) (header p)

theorem chargePatch (p : Nat) (near : Bool) :
    Sheet (p-3) (p+384) (patch p near) 64 := by
  refine ⟨?_,fun b => ?_⟩
  · have left : Scope p (p+256) (first p) :=
      ((dry _).join (strip (pre:=0) _ (by decide))).join (dry _)
    have right : Scope p (p+256) (second p) :=
      (strip (pre:=0) _ (by decide)).join (dry _)
    have front : Scope p (p+256) (fault p near) := by
      unfold fault
      split
      · exact (left.join right).join (dry _)
      exact left
    have : extra near ≤ 128 := by cases near <;> decide
    exact (front.widen (by omega) (by omega)).join
      ((paintRange _).widen (by omega) (by omega))
  cases near
  · apply reserveCost (Price.leftPaid.raise (by decide : 60 ≤ 64))
    simpa only [Mask,Price.left,patch,fault,Bool.false_eq_true,if_false,if_true,first,second,paid,List.map_append,groupMap]
      using maskAll (b:=b) (patch p false)
  apply reserveCost Price.rightPaid
  simpa only [Mask,Price.right,patch,fault,Bool.false_eq_true,if_false,if_true,first,second,paid,List.map_append,groupMap]
    using maskAll (b:=b) (patch p true)

private theorem logScope (p n : Nat) : Scope (p-3) (p+64) (roundLog p n) := by
  have high : Scope (p+64-35) (p+64+0) (group (p+64) 0 Text.right) :=
    strip _ (by decide)
  exact ((strip _ (by decide)).join (high.widen (by omega) (by omega))).join (dry _)

private theorem turnRange (p n k q : Nat) (large : 128 ≤ n) (start : 64 ≤ k) (room : k < n)
    (ceil : q = (n-k+63)/64) :
    Scope (max p (p+k-67)) (p+n) (rounds p n k q) := by
  induction q generalizing k with
  | zero => exact Scope.nil
  | succ q ih =>
    rw [rounds]
    have first := logScope (p+min k (n-64)) (n-k)
    refine (first.widen (by omega) (by omega)).join ?_
    cases q with
    | zero => exact Scope.nil
    | succ j =>
      exact (ih _ (by omega) (by omega) (by omega)).widen (by omega) (by omega)

private theorem cycleCover (p n k q : Nat) :
    Below b (rounds p n k q) (List.replicate q Price.turn).flatten := by
  induction q generalizing k with
  | zero => exact .nil
  | succ q ih =>
    rw [rounds,List.replicate_succ,List.flatten_cons]
    apply append _ (ih _)
    simpa only [Mask,Price.turn,roundLog,List.map_append,groupMap]
      using maskAll (b:=b) (roundLog (p+min k (n-64)) (n-k))

private theorem endBill (p n k q : Nat) (start : 64 ≤ k) (room : k+64 ≤ n)
    (ceil : q = (n-k+63)/64) :
    Sheet (max p (p+k-67)) (p+n) (rounds p n k q ++ ending (p+n-64)) (q*10+11+14) := by
  refine Sheet.append ⟨turnRange _ _ _ _ (by omega) start (by omega) ceil,
    fun _ => reserveCost (Price.turnPaid q) (cycleCover ..)⟩ ⟨?_,fun b => ?_⟩
  · have endRange : Scope (p+n-64) (p+n-64+64) (ending (p+n-64)) :=
      (strip (pre:=0) _ (by decide)).join (dry _)
    exact endRange.widen (by omega) (by omega)
  apply reserveCost Price.dockPaid
  simpa only [Mask,Price.dock,ending,List.map_append,groupMap]
    using maskAll (b:=b) (ending (p+n-64))

theorem homeBill (p n k : Nat) (start : 64 ≤ k) (room : k+64 ≤ n) (last : n < k+448) :
    Sheet (max p (p+k-67)) (p+n) (home p n k) 98 := by
  have back := endBill p n k _ start room rfl
  exact ((Sheet.code Price.tailStartPaid).append back).extend (by omega) (by omega) (by omega)

theorem shortBill (p n : Nat) (big : 512 ≤ n) (low : n < 704) :
    Sheet p (p+n) (code entry ++ direct p n) 151 := by
  have start : Sheet p (p+64) (short p n) 26 := by
    refine ⟨?_,fun b => reserveCost Price.trunkPaid ?_⟩
    · unfold short prelude Utf8.header
      rw [if_pos (by omega : n < 1600)]
      exact (((dry _).join (dry _)).join ((dry _).join Scope.nil)).join
        ((dry _).join (strip (pre:=0) _ (by decide)))
    simpa only [Mask,Price.trunk,short,prelude,if_pos (by omega : n < 1600),
      if_pos (by decide : 512 < 1600),Utf8.header,List.map_append,groupMap]
      using maskAll (b:=b) (short p n)
  have tail := endBill p n 64 ((n-1)/64) (by decide) (by omega) (by omega)
  have joined : Sheet p (p+n)
      (short p n ++ (rounds p n 64 ((n-1)/64) ++ ending (p+n-64))) 151 :=
    (((start.extend (a:=p) (b:=p+n) (j:=26) (by omega) (by omega) (by omega)).append
      (tail.extend (by omega) (by omega) (Nat.le_refl _)))).extend (by omega) (by omega) (by omega)
  simpa only [short,direct,Utf8.body,List.append_assoc] using joined

end Accelerando.Utf8.Mosaic
