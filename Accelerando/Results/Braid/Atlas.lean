import Accelerando.Results.Braid.Twins
import Accelerando.Bounds.Terrace

namespace Accelerando.Braid
open Afterglow Grams

def localAt (k : Nat) (v w : List Bool) := Grams.Same k (panel v) (panel w)

theorem relation (k : Nat) : Equivalence (localAt k) where
  refl _ _ _ _ := rfl
  symm h j lj f := (h j lj f).symm
  trans a b j lj f := (a j lj f).trans (b j lj f)

def pad (K : Nat) (xs : List Nat) := weave (xs.map (K+·))

private theorem mix {v w : List Bool} {k : Nat} (ok : localAt (k+1) v w) (b : Bool) :
    v.count b = w.count b := by
  let f := fun (_ : List Nat) (x : Nat) => if x = (if b then pair else first) then 1 else 0
  have tally (xs : List Bool) (h : List Nat) : read f h (panel xs) = xs.count b := by
    induction xs generalizing h with
    | nil => cases b <;> rfl
    | cons x xs ih =>
      rw [front,Grams.add,ih,List.count_cons]
      have step : read f h (ops x) = if x == b then 1 else 0 := by cases x <;> cases b <;> rfl
      rw [step,Nat.add_comm]
  have eq := Same.observe (f:=f) ok (Nat.zero_lt_succ _) (fun _ _ => rfl)
  rwa [tally,tally] at eq

theorem sameSize {v w : List Bool} {k : Nat} (obs : localAt (k+1) v w) : v.length = w.length := by
  have total (z : List Bool) : z.length = z.count true + z.count false := by
    induction z with
    | nil => rfl
    | cons t ts ih => cases t <;> simp [ih] <;> omega
  rw [total,total w,mix obs true,mix obs false]

private theorem expand (K : Nat) (xs : List Nat) :
    pad K xs = (weave xs).flatMap (brick K) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have unary (n) : (List.replicate n false).flatMap (brick K) = List.replicate n false := by
      induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ,List.flatMap_cons,ih];rfl
    change pulse (K+x) ++ pad K xs = (pulse x ++ weave xs).flatMap (brick K)
    rw [ih,List.flatMap_append,pulse,pulse,List.flatMap_cons,unary,
      ← List.replicate_append_replicate];rfl

theorem same {xs ys : List Nat} (K : Nat) (pos : 0 < xs.length) (len : xs.length = ys.length)
    (vol : demand id xs = demand id ys) : localAt (3*K+2) (pad K xs) (pad K ys) := by
  have per : (weave xs).Perm (weave ys) := by
    rw [List.perm_iff_count]
    intro b
    cases b
    · rw [(rows _).2.1,(rows _).2.1,vol]
    rw [(rows _).1,(rows _).1,len]
  rw [expand,expand]
  cases xs <;> cases ys
  · contradiction
  · contradiction
  · contradiction
  exact swaps K (List.Perm.cons_inv (a:=true) per)

theorem premium (K h : Nat) (xs : List Nat) : price (K+h) (pad K xs) =
    (pad K xs).length + (xs.length*K + Bands.area id xs h) := by
  rw [pad,terrace,(Bands.lift K h xs).1]

/-- Every integer in the interval is achieved by some permutation
    in the same observation fibre. Even allowing arbitrary other
    encodings in the fibre cannot extend either endpoint. -/
theorem atlas (K h : Nat) (xs : List Nat) (pos : 0 < xs.length) (r : Nat) :
    (∃ w, localAt (3*K+2) (pad K xs) w ∧
      price (K+h) w = w.length + (xs.length*K+r)) ↔
    min (demand id xs) h ≤ r ∧ r ≤ min (demand id xs) (xs.length*h) := by
  constructor
  · rintro ⟨w,obs,cost⟩
    have num : w.count true = xs.length := by
      rw [← mix obs true,pad,(rows _).1,List.length_map]
    have vol : w.count false = xs.length*K+demand id xs := by
      rw [← mix obs false,pad,(rows _).2.1,(Bands.lift K h xs).2]
    obtain ⟨ys,size,work,fee⟩ := diagram w (by omega)
    rw [num] at size
    rw [vol] at work
    have bank : Bands.area id ys K = xs.length*K := by
      have eq := sameCharge (K:=K) (by omega) obs
      have length := sameSize obs
      have base : Bands.area id xs 0 = 0 := by simp [Bands.area,demand,List.map_const']
      have cut := premium K 0 xs
      rw [Nat.add_zero,base,Nat.add_zero,length,eq,fee] at cut
      exact Nat.add_left_cancel cut
    have a := Bands.floor id ys (show K ≤ K+h by omega)
    have b := Bands.cap id ys (K+h)
    rw [Nat.mul_add,size] at b
    rw [fee] at cost
    omega
  intro ok
  obtain ⟨ys,size,vol,area⟩ := (Bands.attained _ _ _ _ pos).mpr ok
  refine ⟨pad K ys,same K pos size.symm vol.symm,?_⟩
  rw [premium,size,area]

end Accelerando.Braid
