import Accelerando.Schedule.Quota

namespace Accelerando.Joint

/-- A cyclic capacity ledger. Rows need not be disjoint or have
    integer spacing. Only their aggregate reservations matter. -/
abbrev Rail (R : Type) := Nat → Plan R

namespace Rail
variable {R : Type}

def segment (row : Rail R) (a n : Nat) : Plan R :=
  (List.range n).flatMap fun i => row (a+i)

theorem split (row : Rail R) (a n m : Nat) :
    row.segment a (n+m) = row.segment a n ++ row.segment (a+n) m := by
  simp only [segment,List.range_add,List.flatMap_append,List.flatMap_map,Nat.add_assoc]

structure Ticket (R : Type) where
  count : Nat
  place : Nat → Plan R

def volume (xs : List (Ticket R)) := demand Ticket.count xs

def stream (a : Nat) : List (Ticket R) → Plan R
  | [] => []
  | x :: xs => x.place a ++ stream (a+x.count) xs

theorem place_add (a : Nat) (xs ys : List (Ticket R)) :
    stream a (xs ++ ys) = stream a xs ++ stream (a+volume xs) ys := by
  induction xs generalizing a with
  | nil => simp [volume,demand,stream]
  | cons x xs ih =>
    simp only [List.cons_append,stream,ih,volume,demand,List.map_cons,List.sum_cons,
      Nat.add_assoc,List.append_assoc]

variable {row : Rail R} {q period : Nat}

def Cyclic (row : Rail R) (q period : Nat) :=
  ∀ p, row (p+q) = (row p).map (Slot.delay period)

theorem Cyclic.shift (cycle : row.Cyclic q period) (k p : Nat) :
    row (k*q+p) = (row p).map (Slot.delay (k*period)) := by
  induction k with
  | zero => simp [show (Slot.delay 0 : Slot R → Slot R) = id by funext s; simp [Slot.delay]]
  | succ k ih =>
    rw [Nat.succ_mul,show k*q+q+p = k*q+p+q by omega,cycle,ih,List.map_map,Nat.succ_mul]
    simp [Function.comp_def,Slot.delay,Nat.add_left_comm,Nat.add_comm]

def motif (row : Rail R) (q : Nat) : Loom (Slot R) R :=
  ⟨row.segment 0 q,id⟩

theorem Cyclic.tiles (cycle : row.Cyclic q period) (k : Nat) :
    row.segment 0 (k*q) = ((row.motif q).copies k (· * period)).plan := by
  induction k with
  | zero => simp [segment,Loom.plan,Loom.copies]
  | succ k ih =>
    rw [Nat.succ_mul,split,ih]
    simp only [Loom.plan,Loom.copies,List.range_succ,List.flatMap_append,
      List.flatMap_singleton,List.map_append,List.map_map,Function.comp_def,motif,
      id_eq,Nat.zero_add]
    congr 1
    simp only [segment,Nat.zero_add,List.map_flatMap,cycle.shift]
    rfl

variable [DecidableEq R] {cap : Supply R}

structure Valid (row : Rail R) (cap : Supply R) (q period : Nat) : Prop where
  positive : 0 < period
  cycle : row.Cyclic q period
  fixed : ∀ r t, cap r t = cap r 0
  fits : Fits cap (footprint (.periodic period) (row.segment 0 q))

def Honored (row : Rail R) (x : Ticket R) :=
  ∀ a, Under (x.place a) (row.segment a x.count)

theorem debit {xs : List (Ticket R)} (ok : ∀ x ∈ xs, row.Honored x) (a : Nat) :
    Under (stream a xs) (row.segment a (volume xs)) := by
  induction xs generalizing a with
  | nil => exact Under.refl []
  | cons x xs ih =>
    rw [List.forall_mem_cons] at ok
    rw [stream,show volume (x::xs) = x.count+volume xs from rfl,split]
    exact (ok.1 a).append (ih ok.2 _)

theorem Valid.fold (h : row.Valid cap q period) {actual : Plan R} {k n : Nat}
    (paid : Under actual (row.segment 0 n)) (room : n ≤ k*q) :
    Fits cap (footprint (.periodic (k*period)) actual) := by
  have once : Fits cap (footprint (.periodic period) (row.motif q).plan) := by
    simpa [Loom.plan,motif] using h.fits
  have bound := Loom.fill h.positive k h.fixed once
  rw [← h.cycle.tiles] at bound
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le room
  rw [e,split] at bound
  have all := paid.trans (Under.thin (List.sublist_append_left _ (row.segment (0+n) m)))
  exact fun r t => Nat.le_trans (all.fold _ r t) (bound r t)

theorem Valid.mixed (h : row.Valid cap q period) {xs : List (Ticket R)} {k : Nat}
    (ok : ∀ x ∈ xs, row.Honored x) (room : volume xs ≤ k*q) :
    Fits cap (footprint (.periodic (k*period)) (stream 0 xs)) :=
  h.fold (debit ok 0) room

/-- Every finite prefix fits, including an incomplete last cycle.
    Its placements depend only on prior lengths, not the horizon. -/
theorem Valid.online (h : row.Valid cap q period) {xs : List (Ticket R)}
    (nonempty : 0 < q) (ok : ∀ x ∈ xs, row.Honored x) :
    Fits cap (footprint .single (stream 0 xs)) := by
  have enough : volume xs ≤ (volume xs+1)*q :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ nonempty)
  exact Fits.unfold (Nat.mul_pos (by omega) h.positive) h.fixed (h.mixed ok enough)

end Rail
end Accelerando.Joint
