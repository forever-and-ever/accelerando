import Accelerando.Bounds.Grams
import Accelerando.Results.Braid.Machine

namespace Accelerando.Braid
open Grams Afterglow

def panel (w : List Bool) := (image w).map AArch64.Extend.Insn.word

def ops (b : Bool) := (cell b).map AArch64.Extend.Insn.word
def done := AArch64.Extend.ret.word
def pair := (AArch64.Extend.Insn.pair 0 1 0 0).word
def first := (AArch64.Extend.Insn.write 0 0 0).word

theorem suffix (w : List Bool) : panel w = w.flatMap ops ++ [done] := by
  simp [panel,image,List.map_flatMap,done];rfl

theorem front (b : Bool) (w : List Bool) : panel (b::w) = ops b ++ panel w := by
  rw [suffix,suffix,List.flatMap_cons,List.append_assoc]

/-- Reconstruct the countdown at a cell boundary from at most
    3K−1 preceding instruction words, newest first. -/
def look : Nat → List Nat → Nat
  | k+1,_::t::h => if t = pair then k+1 else look k h.tail
  | _,_ => 0

theorem bounded (K : Nat) (h : List Nat) : look K h = look K (h.take (3*K-1)) := by
  induction K generalizing h with
  | zero => rfl
  | succ k ih =>
    rw [show 3*(k+1)-1 = 3*k+2 by omega]
    match h with
    | [] | [_] => rfl
    | a::b::xs =>
      simp only [List.take_succ_cons,look]
      rw [show (xs.take (3*k)).tail = xs.tail.take (3*k-1) by
        cases k <;> cases xs <;> simp [Nat.mul_succ]]
      rw [← ih]

theorem down (K : Nat) (h : List Nat) : look K h = look (K+1) h - 1 := by
  induction K generalizing h with
  | zero =>
    match h with
    | [] | [_] => rfl
    | _::b::xs => simp [look];split <;> rfl
  | succ k ih =>
    match h with
    | [] | [_] => rfl
    | _::b::xs =>
      simp only [look]
      split
      · rfl
      exact ih _

theorem step (K : Nat) (h : List Nat) (b : Bool) :
    look K ((ops b).reverse ++ h) = next K (look K h) b := by
  cases K with
  | zero => cases b <;> rfl
  | succ k => cases b; exact down k h; rfl

def lastGauge (K : Nat) (h : List Nat) (x : Nat) := if x = done then look K h else 0

def costGauge (K : Nat) (seed h : List Nat) (x : Nat) :=
  if x = pair then 1 else if x = first then tick (look K (h++seed)) false else 0

theorem last (K : Nat) (w : List Bool) (h : List Nat) :
    read (lastGauge K) h (panel w) = (meter K).run (look K h) w := by
  induction w generalizing h with
  | nil => exact Nat.add_zero _
  | cons b w ih =>
    have clean : read (lastGauge K) h (ops b) = 0 := by cases b <;> rfl
    rw [front,add,clean,ih,step,Nat.zero_add];rfl

theorem count (K : Nat) (seed : List Nat) (w : List Bool) (h : List Nat) :
    read (costGauge K seed) h (panel w) = (meter K).cost (look K (h++seed)) w := by
  induction w generalizing h with
  | nil => rfl
  | cons b w ih =>
    have fee : read (costGauge K seed) h (ops b) = tick (look K (h++seed)) b := by
      cases b <;> exact Nat.add_zero _
    rw [front,add,fee,ih,List.append_assoc,step];rfl

theorem sameCharge {v w : List Bool} {K k : Nat} (room : 3*K-1 < k)
    (same : Same k (panel v) (panel w)) : price K v = price K w := by
  have start : lag K v = lag K w := by
    have h := same.observe (f:=lastGauge K) room (by
      intro h x;unfold lastGauge;rw [← bounded])
    rw [last,last] at h
    have zero : look K [] = 0 := by cases K <;> rfl
    rw [zero] at h;exact h
  let seed := (v.flatMap ops).reverse
  have readSeed : look K seed = lag K v := by
    have roll (xs : List Bool) (h : List Nat) :
        look K ((xs.flatMap ops).reverse++h) = (meter K).run (look K h) xs := by
      induction xs generalizing h with
      | nil => rfl
      | cons b xs ih =>
        rw [List.flatMap_cons,List.reverse_append,List.append_assoc,ih,step];rfl
    have eq := roll v []
    rw [List.append_nil,show look K [] = 0 by cases K <;> rfl] at eq; exact eq
  have h := same.observe (f:=costGauge K seed) room (by
    intro h x
    have eq : look K (h++seed) = look K (h.take (3*K-1)++seed) := by
      by_cases small : h.length ≤ 3*K-1
      · rw [List.take_of_length_le small]
      rw [bounded,bounded K (h.take (3*K-1)++seed),
        List.take_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp;omega),List.take_take,Nat.min_self]
    unfold costGauge;rw [eq])
  rw [count,count,List.nil_append,readSeed] at h
  exact h.trans (by rw [start];rfl)

end Accelerando.Braid
