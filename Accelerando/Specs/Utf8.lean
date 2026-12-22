import Accelerando.Core.Stencil

namespace Accelerando.Utf8
open Stencil

abbrev Byte := BitVec 8

def Tail (x : Byte) := 0x80 ≤ x.toNat ∧ x.toNat < 0xc0

def Three (x y : Byte) :=
  (x.toNat = 0xe0 ∧ 0xa0 ≤ y.toNat ∧ y.toNat < 0xc0) ∨
  (0xe1 ≤ x.toNat ∧ x.toNat ≤ 0xec ∧ Tail y) ∨
  (x.toNat = 0xed ∧ 0x80 ≤ y.toNat ∧ y.toNat < 0xa0) ∨
  (0xee ≤ x.toNat ∧ x.toNat ≤ 0xef ∧ Tail y)

def Four (x y : Byte) :=
  (x.toNat = 0xf0 ∧ 0x90 ≤ y.toNat ∧ y.toNat < 0xc0) ∨
  (0xf1 ≤ x.toNat ∧ x.toNat ≤ 0xf3 ∧ Tail y) ∨
  (x.toNat = 0xf4 ∧ 0x80 ≤ y.toNat ∧ y.toNat < 0x90)

inductive Valid : List Byte → Prop
  | empty : Valid []
  | one {x xs} : x.toNat < 0x80 → Valid xs → Valid (x::xs)
  | two {x y xs} : 0xc2 ≤ x.toNat → x.toNat < 0xe0 → Tail y → Valid xs → Valid (x::y::xs)
  | three {x y z xs} : Three x y → Tail z → Valid xs → Valid (x::y::z::xs)
  | four {x y z w xs} : Four x y → Tail z → Tail w → Valid xs → Valid (x::y::z::w::xs)

def start : Past Byte := fun _ => 0

def Quiet (h : Past Byte) :=
  (h 0).toNat < 0xc0 ∧ (h 1).toNat < 0xe0 ∧ (h 2).toNat < 0xf0

def Pair (a x : Byte) :=
  0xc2 ≤ a.toNat ∧ a.toNat ≤ 0xf4 ∧ Tail x ∧
  (a.toNat = 0xe0 → 0xa0 ≤ x.toNat) ∧ (a.toNat = 0xed → x.toNat < 0xa0) ∧
  (a.toNat = 0xf0 → 0x90 ≤ x.toNat) ∧ (a.toNat = 0xf4 → x.toNat < 0x90)

def Test (h : Past Byte) (x : Byte) :=
  if 0xe0 ≤ (h 1).toNat ∨ 0xf0 ≤ (h 2).toNat then Tail (h 0) ∧ Tail x
  else if (h 0).toNat < 0xc0 then ¬ Tail x
  else Pair (h 0) x

abbrev Complete := Accepts Test Quiet

variable {h : Past Byte} {x y z w : Byte} {xs : List Byte}

theorem fresh : Quiet start := by unfold Quiet; decide

private theorem first (q : Quiet h) : Test h x ↔ ¬ Tail x := by
  unfold Quiet at q
  unfold Test
  rw [if_neg (by omega),if_pos q.1]

private theorem second (q : Quiet h) (lead : 0xc0 ≤ x.toNat) :
    Test (push h x) y ↔ Pair x y := by
  unfold Quiet at q
  unfold Test
  rw [if_neg (by simp only [push]; omega),if_neg (by simp only [push]; omega)]
  rfl

private theorem next (d : 0xe0 ≤ (h 1).toNat ∨ 0xf0 ≤ (h 2).toNat) :
    Test h z ↔ Tail (h 0) ∧ Tail z := by rw [Test,if_pos d]

theorem Valid.complete (ok : Valid xs) (q : Quiet h) : Complete h xs := by
  induction ok generalizing h with
  | empty => exact Stencil.nil.mpr q
  | one hx _ ih =>
    rw [Complete,cons,first q]
    refine ⟨?_,ih ?_⟩
    · unfold Tail; omega
    · simp only [Quiet,push] at *; omega
  | two lo hi ty _ ih =>
    rw [Complete,cons,first q,cons,second q (by omega)]
    refine ⟨?_,?_,ih ?_⟩
    · unfold Tail; omega
    · unfold Pair; exact ⟨lo,by omega,ty,by omega⟩
    · simp only [Quiet,push,Tail] at *; omega
  | three head tz _ ih =>
    simp only [Three,Tail] at head
    rw [Complete,cons,first q,cons,second q (by omega),cons,next (Or.inl (by simp [push]; omega))]
    refine ⟨?_,?_,⟨?_,tz⟩,ih ?_⟩
    · unfold Tail; omega
    · unfold Pair Tail; omega
    · simp only [Tail,push]; omega
    · simp only [Quiet,push,Tail] at *; omega
  | four head tz tw _ ih =>
    simp only [Four,Tail] at head
    rw [Complete,cons,first q,cons,second q (by omega),cons,next (Or.inl (by simp [push]; omega)),
      cons,next (Or.inr (by simp [push]; omega))]
    refine ⟨?_,?_,⟨?_,tz⟩,⟨tz,tw⟩,ih ?_⟩
    · unfold Tail; omega
    · unfold Pair Tail; omega
    · simp only [Tail,push]; omega
    · simp only [Quiet,push,Tail] at *; omega

theorem valid (q : Quiet h) (ok : Complete h xs) : Valid xs := by
  induction xs using (measure (@List.length Byte)).wf.induction generalizing h with
  | h xs ih =>
    cases xs with
    | nil => exact .empty
    | cons x xs =>
      rw [Complete,cons,first q] at ok
      obtain ⟨nx,ok⟩ := ok
      unfold Tail at nx
      by_cases single : x.toNat < 0x80
      · apply Valid.one single
        refine ih _ (show List.length _ < List.length _ by simp only [List.length_cons]; omega) ?_ ok
        simp only [Quiet,push] at *; omega
      cases xs with
      | nil => rw [nil] at ok; simp only [Quiet,push] at ok; omega
      | cons y ys =>
        rw [cons,second q (by omega)] at ok
        obtain ⟨head,ok⟩ := ok
        unfold Pair Tail at head
        by_cases small : x.toNat < 0xe0
        · apply Valid.two head.1 small head.2.2.1
          refine ih _ (show List.length _ < List.length _ by simp only [List.length_cons]; omega) ?_ ok
          simp only [Quiet,push] at *; omega
        cases ys with
        | nil => rw [nil] at ok; simp only [Quiet,push] at ok; omega
        | cons z zs =>
          rw [cons,next (Or.inl (by simp [push]; omega))] at ok
          obtain ⟨⟨_,tz⟩,ok⟩ := ok
          by_cases mid : x.toNat < 0xf0
          · apply Valid.three (by unfold Three Tail; omega) tz
            refine ih _ (show List.length _ < List.length _ by simp only [List.length_cons]; omega) ?_ ok
            simp only [Quiet,push,Tail] at *; omega
          cases zs with
          | nil => rw [nil] at ok; simp only [Quiet,push] at ok; omega
          | cons w ws =>
            rw [cons,next (Or.inr (by simp [push]; omega))] at ok
            obtain ⟨⟨_,tw⟩,ok⟩ := ok
            apply Valid.four (by unfold Four Tail; omega) tz tw
            refine ih _ (show List.length _ < List.length _ by simp only [List.length_cons]; omega) ?_ ok
            simp only [Quiet,push,Tail] at *; omega

theorem recognizes : Complete start xs ↔ Valid xs := ⟨valid fresh,fun v => v.complete fresh⟩

instance (h : Past Byte) (x : Byte) : Decidable (Test h x) := by
  unfold Test Pair Tail
  infer_instance

instance (h : Past Byte) : Decidable (Quiet h) := by unfold Quiet; infer_instance

instance (xs : List Byte) : Decidable (Valid xs) :=
  decidable_of_iff (Pass Test start xs ∧ Quiet (after start xs)) recognizes

def answer (base n : Nat) (m : Nat → Byte) :=
  if Valid (block n (fun i => m (base+i))) then 1 else 0

theorem Valid.alphabet (ok : Valid xs) : (0xff : Byte) ∉ xs := by
  induction ok <;> simp only [List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or]
  all_goals
    have byte : (0xff : Byte).toNat = 255 := rfl
    try simp only [Three,Four,Tail] at *
    repeat' first | assumption | constructor | (intro eq; rw [eq] at byte; omega)

end Accelerando.Utf8
