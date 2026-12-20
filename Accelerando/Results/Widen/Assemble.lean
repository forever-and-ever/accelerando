import Accelerando.Results.Widen.Fit

namespace Accelerando.Widen.Calendar
open Joint Joint.Scoreboard V3.Conveyor
open AArch64.Extend (Insn)

def shift (n : Nat) (z : Script) := stretch n n z

def lane (p : Nat) : Nat → Script
  | 0 => opening p
  | i+1 => lane p i ++ shift (4*(3+i)) (lap p)

def circuit (p k r : Nat) := lane p (k-3) ++ shift (4*k) (closing p r)

def script (a k r : Nat) := shift (a/2) (circuit (a%2) k r)

variable {z y : Script} {p k r i : Nat} {s t : Board} {code : List Insn}

theorem Assert.run {d : Nat} (h : Assert z code s t d) : Run s t z :=
  (Scoreboard.checked (names := List.finRange 67) (by simp)).mp h.2.1

private theorem cash (p t n : Nat) : (carry p t).map (Slot.delay n) = carry p (n+t) := by
  unfold carry credit
  split <;> rfl

private theorem link {a b d : Nat} (a' : Done (plan z) a) (b' : Done (plan y) b)
    (lo : a ≤ d) (hi : b ≤ d) : Done (plan (z++y)) d := by
  intro u h
  rw [plan_append,List.mem_append] at h
  exact h.elim (fun h => Nat.le_trans (a' u h) lo) (fun h => Nat.le_trans (b' u h) hi)

structure Span (p k : Nat) (z : Script) : Prop where
  path : Scoreboard.path z = (price (before canonical k)).map Op.expand
  run : Run (empty 0) (advance (4*k) (4*k) seam) z
  pays : Voucher rail p (1+8*k) [] (carry p (4*k)) (plan z)
  time : Done (plan z) (4*k+12)
  age : Dwell 13 z

theorem span (p : Fin 2) (i : Nat) : Span p.val (3+i) (lane p.val i) := by
  induction i with
  | zero =>
    have ⟨a,b⟩ := enter p
    exact ⟨a.1,a.run,b,a.2.2.2,a.2.2.1⟩
  | succ i ih =>
    let k := 3+i
    obtain ⟨a,b⟩ := steady p
    refine ⟨?_,?_,?_,?_,?_⟩
    · have plus : before canonical (3+(i+1)) = before canonical k ++ turn canonical := by
        unfold before
        rw [show 3+(i+1) = k+1 from rfl,List.replicate_succ']
        simp
      unfold lane shift
      have append (x y : Script) : Scoreboard.path (x++y) = Scoreboard.path x ++ Scoreboard.path y := List.map_append
      rw [plus,append,ih.path,path_stretch,a.1]
      simp [price,k]
    · have right := a.run.delay (4*k)
      rw [show advance (4*k) (4*k) (advance 4 4 seam) =
          advance (4*(3+(i+1))) (4*(3+(i+1))) seam by simp [advance,k,Nat.mul_add,Nat.add_assoc]]
        at right
      exact ih.run.append right
    · have step := Voucher.move funded.cycle (4*k) b
      rw [Nat.mul_one,cash,cash,Nat.add_zero,show 4*k*2+(p.val+1) = p.val+(1+8*k) by omega] at step
      rw [lane,plan_append,shift,translatedPlan,
        show 1+8*(3+(i+1)) = 1+8*k+8 by unfold k; omega,
        show 4*(3+(i+1)) = 4*k+4 by unfold k; omega]
      exact ih.pays.join step
    · exact link ih.time (located (4*k) _ a.2.2.2) (by omega) (by unfold k; omega)
    exact ih.age.append (a.2.2.1.move (Nat.le_refl _) (Nat.le_refl _))

structure Receipt (a k r : Nat) (z : Script) : Prop where
  path : Scoreboard.path z = (Widen.path k r).map Op.expand
  run : ∃ t, Run (empty 0) t z
  pays : Under (plan z) (Rail.segment rail a (2+8*k+r))
  begins : Service.From (a/2) (plan z)
  time : Done (plan z) ((a+(2+8*k+r)+1)/2+11)
  age : Dwell 13 z

theorem verified (a k r : Nat) (lo : 3 ≤ k) (hi : r < 8) :
    Receipt a k r (script a k r) := by
  let p : Fin 2 := ⟨a%2,Nat.mod_lt _ (by decide)⟩
  have h := span p (k-3)
  rw [show 3+(k-3) = k by omega] at h
  obtain ⟨u,v⟩ : finish p.val r := leave p ⟨r,hi⟩
  have laneRun := h.run.append (u.run.delay (4*k))
  refine ⟨?_,⟨_,(laneRun.delay (a/2)).weaken ⟨Nat.zero_le _,fun _ => Nat.zero_le _⟩⟩,?_,
    future _ _,?_,?_⟩
  · have append (x y : Script) : Scoreboard.path (x++y) = Scoreboard.path x ++ Scoreboard.path y := List.map_append
    change Scoreboard.path (stretch _ _ (lane p.val _ ++ stretch _ _ (closing p.val r))) = _
    rw [path_stretch,append,h.path,path_stretch,u.1]
    simp [Widen.path,before,trace,price]
  · have tail := Voucher.move funded.cycle (4*k) v
    rw [Nat.mul_one,cash,Nat.add_zero,show 4*k*2+(p.val+1) = p.val+(1+8*k) by omega] at tail
    have all := Voucher.move funded.cycle (a/2) (h.pays.join tail)
    rw [Nat.mul_one,show a/2*2+p.val = a by unfold p; simp; omega,
      show 1+8*k+(r+1) = 2+8*k+r by omega] at all
    unfold script circuit shift
    rw [translatedPlan,plan_append,translatedPlan]
    exact all.cash
  · have endAt := link h.time (located (4*k) _ u.2.2.2) (d := 4*k+(p.val+r+3)/2+11)
      (by omega) (by omega)
    rw [show (a+(2+8*k+r)+1)/2+11 = a/2+(4*k+(p.val+r+3)/2+11) by
      show _ = _+(4*k+(a%2+r+3)/2+11)
      omega]
    exact located _ _ endAt
  exact (h.age.append (u.2.2.1.move (Nat.le_refl _) (Nat.le_refl _))).move
    (Nat.le_refl _) (Nat.le_refl _)

end Accelerando.Widen.Calendar
