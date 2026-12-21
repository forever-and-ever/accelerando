import Accelerando.Results.Utf8.Brake.Run

namespace Accelerando.Utf8.Brake
open Stencil X86.SysV
open Dual (pairs fork surveyed)

variable {p q j i k : Nat} {v : Stream}

/-- Distinguish where a fault is detected from the byte that caused it. -/
structure Local (v : Stream) (q j : Nat) : Prop where
  error : j < q → ∃ r, r < 64 ∧ ¬ good v (64*j+r)
  outside : ∀ i, i < q*64 → i/64 ≠ j → good v i

def puncture (j i : Nat) : Byte := if i = 64*j then 0xff else 0

/-- j = q is the valid control. No hypotheses on bytes beyond the slice. -/
theorem isolated (bytes : ∀ i, i < q*64 → v i = puncture j i) : Local v q j := by
  constructor
  · intro lt
    refine ⟨1,by decide,?_⟩
    have hit : lane start v (64*j+1) 0 = 0xff := by
      simp only [lane, Nat.zero_lt_succ, if_true, Nat.add_sub_cancel, Nat.sub_zero]
      rw [bytes _ (by omega)]
      simp [puncture]
    have after : v (64*j+1) = 0 := by rw [bytes _ (by omega)]; simp [puncture]
    rw [good,Test,hit,after]
    unfold Pair Tail
    split <;> decide +kernel
  intro i lt other
  have quiet (k : Nat) (le : k ≤ 2) : lane start v i k = 0 := by
    rw [lane]
    split
    · rw [bytes _ (by omega),puncture,if_neg (by omega)]
    rfl
  have ascii : v i = 0 := by rw [bytes i lt,puncture,if_neg (by omega)]
  rw [good,Test,quiet 0 (by decide),quiet 1 (by decide),quiet 2 (by decide),ascii]
  unfold Pair Tail
  decide +kernel

def count (q j : Nat) := min (pairs q) (if j < fork q then j else j-fork q+1)

theorem Local.scan (fault : Local v q j) (big : 512 ≤ q) (inside : i < pairs q) :
    surveyed v (q*64) i ↔ i < count q j := by
  rw [surveyed,Seen,Dual.middle big,Dual.low]
  have := Dual.split big
  unfold count
  constructor
  · rintro ⟨lo,hi⟩
    by_cases first : j < fork q
    · rw [if_pos first]
      apply Nat.lt_of_not_ge
      intro h
      obtain ⟨r,lt,bad⟩ := fault.error (by omega)
      apply bad
      simpa using lo (64*j+r) (by omega)
    rw [if_neg first]
    apply Nat.lt_of_not_ge
    intro h
    obtain ⟨r,lt,bad⟩ := fault.error (by omega)
    apply bad
    have le := hi (64*j+r-fork q*64) (by omega)
    rwa [show fork q*64+(64*j+r-fork q*64) = 64*j+r by omega] at le
  intro before
  constructor <;> intro u hu <;> apply fault.outside <;> split at before <;> omega

theorem Local.stops (fault : Local v q j) (big : 512 ≤ q) :
    Stops v (q*64) (count q j) := by
  have le : count q j ≤ pairs q := Nat.min_le_left ..
  rw [← Dual.count big] at le
  refine ⟨le,?_,?_⟩
  · intro i lt
    exact (fault.scan big (by rw [← Dual.count big]; omega)).mpr lt
  intro lt passed
  rw [Dual.count big] at lt
  exact (Nat.lt_irrefl _) ((fault.scan big lt).mp passed)

variable (z : Pitch)

def instructions (q k : Nat) (z : Pitch := .h28) := 57+2*z.lead+73*k+(if k < pairs q then 4 else 2139)

private theorem steps (p n i k : Nat) : (turns z p n i k).length = 73*k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [turns,List.length_append,ih,Nat.mul_succ,Nat.add_comm]
    congr 1

private theorem tail (p n i k : Nat) : (rounds p n i k).length = 38*k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [rounds,List.length_append,ih,Nat.mul_succ,Nat.add_comm]
    congr 1

theorem length (big : 512 ≤ q) : (route z p (q*64) k).length = instructions q k z := by
  have opening : (code Dual.entry ++ Dual.start p (q*64) z).length = 57+2*z.lead := by
    simp only [Dual.start,code,group,List.length_append,List.length_map]
    cases z <;> rfl
  rw [route,List.length_append,List.length_append,opening,steps z,instructions,finish,Dual.count big]
  split
  · rfl
  simp only [Dual.resume,ending,code,group,List.length_append,List.length_map,tail]
  rfl

theorem retiredCount (proof : mismatch.Closed) {e t tr} (ok : Legal e)
    (run : (validator z).returns e t tr) (width : Slice.size e = q*64) (big : 512 ≤ q)
    (fault : Local (fun i => e.data (Slice.base e+i)) q j) :
    tr.length = instructions q (count q j) z := by
  obtain ⟨k,hit,rfl⟩ := (machine z proof).2 ok run (by omega)
  rw [width] at hit ⊢
  rw [hit.unique (fault.stops big),length z big]

end Accelerando.Utf8.Brake
