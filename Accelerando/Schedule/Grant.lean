import Accelerando.Schedule.Voucher

namespace Accelerando.Joint.Scoreboard

variable {K R : Type} [DecidableEq K] [DecidableEq R]

/-- A unit-rate reservation with timed register interfaces. The two
    interfaces are relative to the beginning and end of the purchased
    interval. A block must settle the preceding debt and may draw
    a fresh advance repayable by its successor. -/
structure Grant (rail : Rail R) (age lag a n : Nat) (s t : File K Nat)
    (z : Tile K R) (ops : List (Instruction K R)) (owed debt : Plan R := []) : Prop where
  path : Scoreboard.path z = ops
  order : Run (advance a a s) (advance (a+n) (a+n) t) z
  paid : Voucher rail a n debt owed (plan z)
  dwell : Dwell age z
  ready : Service.From a (plan z)
  done : Done (plan z) (a+n+lag)

namespace Grant
variable {rail : Rail R} {age lag a m n : Nat} {s t u : File K Nat}
    {z y : Tile K R} {xs ys : List (Instruction K R)} {r p q : Plan R}

theorem buy (a : Nat) (cyclic : rail.Cyclic 1 1)
    (path : Scoreboard.path z = xs)
    (run : Run s (advance n n t) z)
    (bill : Voucher rail 0 n p r (plan z))
    (ageLimit : Dwell age z) (last : Done (plan z) (n+lag)) :
    Grant rail age lag a n s t (stretch a a z) xs
      (r.map (Slot.delay a)) (p.map (Slot.delay a)) := by
  refine ⟨(path_stretch a a z).trans path,?_,?_,
    ageLimit.move (Nat.le_refl _) (Nat.le_refl _),future a z,?_⟩
  · simpa only [advance,Nat.add_assoc] using run.delay a
  · rw [translatedPlan]
    simpa only [Nat.mul_one,Nat.add_zero] using Voucher.move cyclic a bill
  rw [Nat.add_assoc]
  exact located _ _ last

theorem thenDo (h : Grant rail age lag a n s t z xs r p)
    (k : Grant rail age lag (a+n) m t u y ys p q) :
    Grant rail age lag a (n+m) s u (z++y) (xs++ys) r q := by
  refine ⟨?_,?_,?_,h.dwell.append k.dwell,?_,?_⟩
  · rw [show Scoreboard.path (z++y) = Scoreboard.path z ++ Scoreboard.path y
      from List.map_append,h.path,k.path]
  · rw [← Nat.add_assoc]
    exact h.order.append k.order
  · rw [plan_append]
    exact h.paid.borrow k.paid
  · rw [plan_append]
    intro b mem
    exact (List.mem_append.mp mem).elim (h.ready b)
      (fun here => Nat.le_trans (Nat.le_add_right ..) (k.ready b here))
  rw [plan_append]
  intro b mem
  exact (List.mem_append.mp mem).elim (fun here => Nat.le_trans (h.done b here) (by omega))
    (fun here => Nat.le_trans (k.done b here) (by omega))

theorem seats (h : Grant rail age lag a n s t z xs r p) :
    placed .single (jobs xs) (plan z) := by
  rw [← h.path]
  exact (h.order.weaken (s:=empty 0) ⟨Nat.zero_le _,fun _ => Nat.zero_le _⟩).placed

end Grant
end Accelerando.Joint.Scoreboard
