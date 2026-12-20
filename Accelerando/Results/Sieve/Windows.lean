import Accelerando.Results.Sieve.Funding

namespace Accelerando.Sieve.Funding
open Joint V3.Conveyor

def interval (a n t : Nat) := if a ≤ t ∧ t < a+n then 1 else 0

def run (n : Nat) : Supply Port
  | .integer, t => interval 10 n t + interval 23 n t + interval 24 n t
  | .vector, t => 2 * interval 26 n t
  | .branch, t => interval 12 n t
  | _, _ => 0

def boot : Supply Port
  | .integer, t => bit 13 t
  | .predicate, t => interval 11 2 t
  | _, _ => 0

def increase (q n : Nat) : Supply Port :=
  fun u t => bus (q+n) u t - bus q u t

def opening (p : Nat) : Supply Port := fun u t => increase p 8 u t + boot u t
def stride (p k : Nat) : Supply Port :=
  fun u t => increase (p+8) (12*k) u t + run (4*k) u t
def closing (p r : Nat) : Supply Port :=
  fun u t => increase (p+8) r u t + edge 0 2 0 u t

private theorem shift_plus {R : Type} (s : Nat) (f g : Supply R) (u : R) (t : Nat) :
    Pays.shift s (fun i j => f i j + g i j) u t =
      Pays.shift s f u t + Pays.shift s g u t := by
  unfold Pays.shift
  split <;> simp

private theorem feed (n d : Nat) (u : Port) (t : Nat) :
    dispatch d u t + Pays.shift d (dispatch n) u t = dispatch (d+n) u t := by
  cases u <;> simp [dispatch,Pays.shift] <;> (repeat' first | omega | split)

private theorem feed_more {n d e : Nat} (room : d+n ≤ e) (u : Port) (t : Nat) :
    dispatch d u t + Pays.shift d (dispatch n) u t ≤ dispatch e u t := by
  rw [feed]
  cases u <;> simp [dispatch] <;> (repeat' first | omega | split)

private theorem pump (d p n : Nat) (u : Port) (t : Nat) :
    bus (3*d+p) u t + Pays.shift d (increase p n) u t = bus (3*d+p+n) u t := by
  by_cases early : t < d+15
  · have past (j : Nat) : bus (3*d+p+j) u t = bus (3*d+p) u t := by
      by_cases k : t < 15
      · simp [bus,k]
      have le : (t-15)*3+3 ≤ 3*d+p := by omega
      have A : min 3 (3*d+p+j-(t-15)*3) = 3 := by omega
      have B : min 3 (3*d+p-(t-15)*3) = 3 := by omega
      simp [bus,k,bit,A,B,show (t-15)*3 < 3*d+p+j by omega,show (t-15)*3 < 3*d+p by omega]
    rw [past, Pays.shift]
    split
    · simp [increase,bus,show t-d < 15 by omega]
    simp
  have rebase (j : Nat) : bus (3*d+p+j) u t = bus (p+j) u (t-d) := by
    rw [bus,bus,if_neg (by omega),if_neg (by omega)]
    simp only [bit,show 3*d+p+j-(t-15)*3 = p+j-(t-d-15)*3 by omega,
      show (t-15)*3 < 3*d+p+j ↔ (t-d-15)*3 < p+j by omega]
  have now := rebase 0
  simp only [Nat.add_zero] at now
  rw [now,rebase n,Pays.shift,if_pos (by omega),increase]
  suffices bus p u (t-d) ≤ bus (p+n) u (t-d) by omega
  cases u <;> simp [bus,bit] <;> (repeat' first | omega | split)

private theorem step (s k n t : Nat) :
    bit (s+k) t + (if s ≤ t then interval k n (t-s) else 0) = bit (s+n+k) t := by
  unfold bit interval
  repeat' first | omega | split

private theorem rotate (d n : Nat) (u : Port) (t : Nat) :
    wheel d u t + Pays.shift d (run n) u t = wheel (d+n) u t := by
  have i := step d 10 n t
  have j := step d 23 n t
  have k := step d 24 n t
  have b := step d 12 n t
  have v := step d 26 n t
  by_cases e : d ≤ t <;> cases u <;> simp [wheel,Pays.shift,run,e] <;>
    simp only [e,ite_false,ite_true] at i j k b v <;> omega

private theorem launch (s : Nat) (u : Port) (t : Nat) :
    edge s s s u t + Pays.shift s boot u t = edge (s+13) (s+2) s u t := by
  have a : bit s t + (if s ≤ t then bit 13 (t-s) else 0) = bit (s+13) t := by
    unfold bit
    repeat' first | omega | split
  have mask := step s 11 2 t
  cases u <;> simp [edge,Pays.shift,boot] <;> omega

private theorem finish {s b e : Nat} (lo : s+50 ≤ b) (hi : b+2 ≤ e) (u : Port) (t : Nat) :
    edge (s+13) (s+2) s u t + Pays.shift b (edge 0 2 0) u t ≤ edge e e e u t := by
  have one (a v n m : Nat) (first : a ≤ b) (second : b+n ≤ v+m) :
      bit a t + (if b ≤ t then bit n (t-b) else 0) ≤ bit (v+m) t := by
    unfold bit
    repeat' first | omega | split
  have i := one (s+12) e 12 12 (by omega) (by omega)
  have j := one (s+49) e 49 49 (by omega) (by omega)
  have k := one (s+46) e 46 46 (by omega) (by omega)
  have m := one (s+13) e 13 13 (by omega) (by omega)
  have l := one (s+50) e 50 50 (by omega) (by omega)
  have p := one (s+2+11) e 13 11 (by omega) (by omega)
  have a : bit (s+13) t ≤ bit e t := by unfold bit; repeat' first | omega | split
  have zero : bit 0 (t-b) = 0 := by simp [bit]
  by_cases h : b ≤ t <;> cases u <;> simp [edge,Pays.shift,h,zero] <;>
    simp only [h,ite_false,ite_true] at i j k m l p <;> omega

private theorem monotone {b e : Nat} (ok : b ≤ e) (u : Port) (t : Nat) :
    wheel b u t ≤ wheel e u t := by
  have le (n : Nat) : bit (b+n) t ≤ bit (e+n) t := by
    unfold bit; repeat' first | omega | split
  cases u <;> simp [wheel] <;>
    first | exact le _ | exact Nat.mul_le_mul_left 2 (le _) |
      exact Nat.add_le_add (Nat.add_le_add (le _) (le _)) (le _)

theorem open_funds (a : Nat) (u : Port) (t : Nat) :
    fund a u t + (Pays.shift (a/3) (dispatch 3) u t +
      Pays.shift (a/3) (opening (a%3)) u t) ≤ (middle a 3 0).balance u t := by
  have b := pump (a/3) (a%3) 8 u t
  rw [Nat.div_add_mod] at b
  unfold opening
  rw [shift_plus]
  simp only [fund,start,middle,Cut.balance,Nat.mul_zero,Nat.add_zero]
  have := feed 3 (a/3) u t
  have := launch (a/3) u t
  omega

theorem loop_funds (a k f n w : Nat) (u : Port) (t : Nat) :
    (middle a f k).balance u t + (Pays.shift (a/3+f) (dispatch w) u t +
      Pays.shift (a/3+4*k) (stride (a%3) n) u t) ≤ (middle a (f+w) (k+n)).balance u t := by
  have b := pump (a/3+4*k) (a%3+8) (12*n) u t
  rw [show 3*(a/3+4*k)+(a%3+8) = a+8+12*k by omega] at b
  unfold stride
  rw [shift_plus]
  simp only [middle,Cut.balance]
  have := feed w (a/3+f) u t
  have := rotate (a/3+4*k) (4*n) u t
  rw [Nat.mul_add,Nat.mul_add,← Nat.add_assoc (a/3) f,← Nat.add_assoc (a/3) (4*k),
    ← Nat.add_assoc (a+8) (12*k)]
  omega

theorem close_funds (a k f r : Nat) (full : 14 ≤ k) (room : f+6 ≤ 4*k+2)
    (u : Port) (t : Nat) :
    (middle a f k).balance u t + (Pays.shift (a/3+f) (dispatch 6) u t +
      Pays.shift (a/3+4*k) (closing (a%3) r) u t) ≤ fund (a+(8+12*k+r)) u t := by
  let e := (a+(8+12*k+r))/3
  have b := pump (a/3+4*k) (a%3+8) r u t
  rw [show 3*(a/3+4*k)+(a%3+8) = a+8+12*k by omega,
    show a+8+12*k+r = a+(8+12*k+r) by omega] at b
  have := feed_more (show a/3+f+6 ≤ e by unfold e; omega) u t
  have := finish (s := a/3) (b := a/3+4*k) (e := e) (by omega) (by unfold e; omega) u t
  have := monotone (show a/3+4*k ≤ e by unfold e; omega) u t
  unfold closing
  rw [shift_plus]
  simp only [fund,start,Cut.balance,middle]
  unfold e at *
  omega

end Accelerando.Sieve.Funding
