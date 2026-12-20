import Accelerando.Results.Sieve.Fit

namespace Accelerando.Sieve.Calendar
open Joint Joint.Scoreboard V3.Conveyor Funding
open AArch64.Stencil (Insn Reg)

theorem Audit.run {z : Script} {code : List Insn} {s t : Board}
    {w k d : Nat} {cost : Supply Port} (h : Audit z code s t w k d cost) : Run s t z :=
  (Scoreboard.checked (names := List.finRange 67) (by simp)).mp h.2.1

def seam (a f k : Nat) := advance (a/3+f) (a/3+4*k) boundary

structure Prefix (a f k : Nat) (z : Script) : Prop where
  decoded : path z = expand (entry ++ (List.replicate k turn).flatten)
  ordered : Run (empty 0) (seam a f k) z
  paid : Pays (fund a) (middle a f k).balance (plan z)
  done : Done (plan z) (a/3+4*k+31)

variable {a f k : Nat} {z : Script}

def first (a : Nat) := stretch (a/3) (a/3) (init (a%3))

theorem start (a : Nat) : Prefix a 3 0 (first a) := by
  have h : entrance (a%3) := doors ⟨a%3,Nat.mod_lt _ (by decide)⟩
  have run := Audit.run h
  obtain ⟨e,_,gap,done,front,back⟩ := h
  refine ⟨?_,?_,cover front back (open_funds a),?_⟩
  · simp only [first,path_stretch,e,List.replicate_zero,List.flatten_nil,List.append_nil]
  · have proof := run.stretch gap (show a/3 ≤ a/3+0 from Nat.le_refl _)
    have settle : advance (a/3) (a/3) (advance 3 0 boundary) = seam a 3 0 := by
      simp [advance,seam,Nat.add_assoc]
    rw [settle] at proof
    apply proof.weaken
    exact ⟨Nat.zero_le _,fun _ => Nat.zero_le _⟩
  intro s hs
  exact Nat.le_trans (stretch_done done (show a/3 ≤ a/3+0 from Nat.le_refl _) s hs) (by omega)

def join (a f k : Nat) (z block : Script) :=
  z ++ stretch (a/3+f) (a/3+4*k) block

private theorem push (i j : Nat) : List.replicate (i+j) turn =
    List.replicate i turn ++ List.replicate j turn := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]

theorem append {n w : Nat} {extra : Script} (ok : Prefix a f k z)
    (skew : f ≤ 4*k+3)
    (h : Audit extra (List.replicate n turn).flatten boundary (advance w (4*n) boundary)
      w 3 (4*n+28) (stride (a%3) n)) : Prefix a (f+w) (k+n) (join a f k z extra) := by
  have run := Audit.run h
  obtain ⟨e,_,gap,done,front,back⟩ := h
  have lim : a/3+f ≤ a/3+4*k+3 := by omega
  refine ⟨?_,?_,?_,?_⟩
  · rw [join,push,List.flatten_append,← List.append_assoc]
    have pa (x y : Script) : path (x++y) = path x ++ path y := List.map_append
    rw [pa,path_stretch,ok.decoded,e]
    simp [expand]
  · apply ok.ordered.append
    have next := run.stretch gap lim
    have shift : advance (a/3+f) (a/3+4*k) (advance w (4*n) boundary) = seam a (f+w) (k+n) := by
      simp [seam,advance,Nat.mul_add,Nat.add_assoc]
    rw [shift] at next
    exact next
  · rw [join,plan,List.flatMap_append]
    exact ok.paid.append (cover front back (loop_funds a k f n w))
  intro s hs
  rw [join,plan,List.flatMap_append,List.mem_append] at hs
  rcases hs with present|present
  · exact Nat.le_trans (ok.done s present) (by omega)
  exact Nat.le_trans (stretch_done done lim s present) (by omega)

def press (a : Nat) : Nat → Script
  | 0 => first a
  | i+1 => join a (3+7*i) (2*i) (press a i) (double (a%3))

theorem packed (a i : Nat) : Prefix a (3+7*i) (2*i) (press a i) := by
  induction i with
  | zero => exact start a
  | succ i ih =>
    rw [press,show 3+7*(i+1) = 3+7*i+7 by omega,show 2*(i+1) = 2*i+2 by omega]
    exact append ih (by omega) (burst ⟨a%3,Nat.mod_lt _ (by decide)⟩)

def extend (a : Nat) : Nat → Script
  | 0 => press a 7
  | i+1 => join a (52+4*i) (14+i) (extend a i) (single (a%3))

theorem extended (a i : Nat) : Prefix a (52+4*i) (14+i) (extend a i) := by
  induction i with
  | zero => exact packed a 7
  | succ i ih =>
    rw [extend,show 52+4*(i+1) = 52+4*i+4 by omega]
    exact append (n:=1) (w:=4) (k:=14+i) (f:=52+4*i) ih (by omega) (steady ⟨a%3,Nat.mod_lt _ (by decide)⟩)

def stitch (a k r : Nat) :=
  join a (4*k-4) k (extend a (k-14)) (rest (a%3) r)

structure Finished (a k r : Nat) (z : Script) : Prop where
  decoded : path z = expand (trace k r)
  ordered : Run (empty 0) (advance (a/3+(4*k-4)) (a/3+4*k) exitBoard) z
  paid : Pays (fund a) (fund (a+(8+12*k+r))) (plan z)
  done : Done (plan z) (a/3+4*k+50)

theorem checked (a k r : Nat) (full : 14 ≤ k) (small : r < 12) :
    Finished a k r (stitch a k r) := by
  have pre := extended a (k-14)
  rw [show 14+(k-14) = k by omega,show 52+4*(k-14) = 4*k-4 by omega] at pre
  have h : finish (a%3) r := exits ⟨_,Nat.mod_lt a (by decide)⟩ ⟨_,small⟩
  have run := Audit.run h
  obtain ⟨e,_,gap,done,front,back⟩ := h
  have lim : a/3+(4*k-4) ≤ a/3+4*k+0 := by omega
  refine ⟨?_,pre.ordered.append (run.stretch gap lim),?_,?_⟩
  · unfold stitch join trace
    have pa (x y : Script) : path (x++y) = path x ++ path y := List.map_append
    rw [pa,path_stretch,e,pre.decoded]
    simp [expand]
  · rw [stitch,join,plan,List.flatMap_append]
    exact pre.paid.append (cover front back (close_funds a k _ r full (by omega)))
  intro s hs
  rw [stitch,join,plan,List.flatMap_append,List.mem_append] at hs
  rcases hs with present|present
  · exact Nat.le_trans (pre.done s present) (by omega)
  exact stretch_done done lim s present

end Accelerando.Sieve.Calendar
