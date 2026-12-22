import Accelerando.Bounds.Guesses

namespace Accelerando.Census.Density
variable {X K : Type} {s a b : Nat} {P : K → X → Prop}

theorem someOf (xs : List K) (h : ∀ i ∈ xs, Density (P i) s a b) :
    Density (fun x => ∃ i ∈ xs, P i x) s (xs.length*a) b := by
  induction xs with
  | nil =>
    intro m _ _ hit
    cases m with
    | zero => simp
    | succ m => simpa using hit 0
  | cons y ys ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp h
    rw [List.length_cons,Nat.succ_mul]
    exact ((ih rest).union first).narrow (by
      rintro x ⟨i,h,k⟩
      obtain rfl|h := List.mem_cons.mp h
      · exact .inr k
      exact .inl ⟨_,h,k⟩)

end Accelerando.Census.Density

namespace Accelerando.Embargo
open Census
variable {q n a d : Nat} {p : Word q n → Prop}

def Apart (i : Fin q) (p : Word q n → Prop) :=
  ∀ x y, (∀ j, j ≠ i → x j = y j) → p x → p y

theorem exactGuess {i : Fin q} (v : Fin n)
    (outside : Apart i p) (rate : Density p (n^q) a d) :
    Density (fun x => x i = v ∧ p x) (n^q) a (n*d) := by
  intro m f inj inside
  let both := (Code.index m).pair (Code.index n)
  let plug := fun z : Fin (m*n) => fun j =>
    if j = i then (both.read z).2 else f (both.read z).1 j
  have fresh (z) : p (plug z) := outside _ _ (fun j ne => by simp [plug,ne])
    (inside (both.read z).1).2
  rw [← Nat.mul_assoc]
  apply rate plug _ fresh
  intro x y eq
  have h : both.read x = both.read y := by
    apply Prod.ext
    · apply inj
      funext j
      by_cases e : j = i
      · subst j; exact (inside _).1.trans (inside _).1.symm
      simpa only [plug,if_neg e] using congrFun eq j
    simpa [plug] using congrFun eq i
  simpa only [both.right] using congrArg both.rank h

theorem wrongGuess {i : Fin q} (v : Fin n)
    (outside : Apart i p) (rate : Density p (n^q) a d) :
    Density (fun x => x i ≠ v ∧ p x) (n^q) ((n-1)*a) (n*d) := by
  let xs := (List.finRange n).erase v
  have size : xs.length = n-1 := by simp [xs,List.length_erase_of_mem]
  rw [← size]
  apply (Density.someOf (P:=fun w x => x i = w ∧ p x) xs
    (fun w _ => exactGuess w outside rate)).narrow
  exact fun x h => ⟨x i,by simp [xs,List.mem_erase_of_ne h.1],rfl,h.2⟩

def prizes (n : Nat) : Nat → Nat → Nat
  | 0,k => if k = 0 then 1 else 0
  | m+1,k => prizes n m (k-1) + (n-1)*prizes n m k

abbrev Ticket (q n : Nat) := List (Fin q × Fin n)

def hits (x : Word q n) (xs : Ticket q n) :=
  xs.filter (fun c => decide (x c.1 = c.2))

theorem elsewhere {i : Fin q} {xs : Ticket q n} (out : i ∉ xs.map Prod.fst) (k : Nat) :
    Apart i (fun x => k ≤ (hits x xs).length) := by
  intro x y agree
  have e : hits x xs = hits y xs := by
    apply List.filter_congr
    intro c mem
    rw [agree c.1 (by intro h;exact out (h ▸ List.mem_map_of_mem mem))]
  dsimp only
  rw [e]
  exact id

theorem tailBound (xs : Ticket q n) (unique : (xs.map Prod.fst).Nodup) (k : Nat) :
    Density (fun x => k ≤ (hits x xs).length) (n^q) (prizes n xs.length k) (n^xs.length) := by
  induction xs generalizing k with
  | nil =>
    intro m f inj inside
    cases k with
    | zero =>
      simpa only [List.length_nil,Nat.pow_zero,prizes,if_true,Nat.mul_one] using
        Code.count (Code.index m) ((Code.index n).array q) f inj
    | succ k =>
      cases m with
      | zero => simp
      | succ m => simpa [hits] using inside 0
  | cons c xs ih =>
    obtain ⟨out,distinct⟩ := List.nodup_cons.mp unique
    rw [List.length_cons,prizes,Nat.pow_succ,Nat.mul_comm _ n]
    refine ((exactGuess c.2 (elsewhere out (k-1)) (ih distinct _)).union
      (wrongGuess c.2 (elsewhere out k) (ih distinct _))).narrow ?_
    intro x ok
    by_cases e : x c.1 = c.2
    · simp [hits,e] at ok
      exact .inl ⟨e,by unfold hits;omega⟩
    exact .inr ⟨e,by simpa [hits,e] using ok⟩

/-- Advice selects a whole transcript. Even its addresses may depend
    on the advice. No assumption of stochastic independence. -/
structure Wheel (q n a m : Nat) where
  showAt : Fin a → Ticket q n
  length : ∀ i, (showAt i).length = m
  distinct : ∀ i, ((showAt i).map Prod.fst).Nodup

namespace Wheel
variable {m : Nat} (w : Wheel q n a m)

def Lucky (k : Nat) (x : Word q n) := ∃ i, k ≤ (hits x (w.showAt i)).length

theorem odds (k : Nat) :
    Density (w.Lucky k) (n^q) (a*prizes n m k) (n^m) := by
  have h := Density.someOf (P:=fun i x => k ≤ (hits x (w.showAt i)).length)
    (s:=n^q) (a:=prizes n m k) (b:=n^m) (List.finRange a)
    (fun i _ => by simpa only [w.length i] using tailBound _ (w.distinct i) k)
  rw [List.length_finRange] at h
  exact h.narrow (fun _ ⟨i,r⟩ => ⟨i,List.mem_finRange _,r⟩)

theorem impossible {k : Nat} (pos : 0 < n) (small : a*prizes n m k < n^m) :
    ∃ x, ¬w.Lucky k x :=
  (w.odds k).escape ((Code.index n).array q) (Nat.pow_pos pos) small

private theorem lookup {xs : Ticket q n} {j : Fin q} {v : Fin n}
    (unique : (xs.map Prod.fst).Nodup) (mem : (j,v) ∈ xs) : xs.lookup j = some v := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp unique
    obtain rfl|m := List.mem_cons.mp mem
    · simp
    have ne : j ≠ z.1 := fun h => out (h ▸ List.mem_map_of_mem (f:=Prod.fst) m)
    have no : (j == z.1) = false := beq_eq_false_iff_ne.mpr ne
    simp [List.lookup,no,ih tail m]

/-- At most one assembled early value per cell per transcript.
    Filling advice holes with a dummy value only helps the rival. -/
theorem spoil (small : a < n) : ∃ x, ¬ w.Lucky 1 x := by
  let dummy : Fin n := ⟨0,by omega⟩
  let read : Fin q → Fin a → Fin n := fun k i =>
    ((w.showAt i).lookup k).getD dummy
  obtain ⟨x,avoid⟩ := misses read small
  refine ⟨x,?_⟩
  rintro ⟨i,h⟩
  obtain ⟨⟨j,v⟩,mem⟩ := List.exists_mem_of_ne_nil (l:=hits x (w.showAt i))
    (fun no => by rw [no] at h;contradiction)
  obtain ⟨m,ok⟩ := List.mem_filter.mp mem
  have hit : x j = v := of_decide_eq_true ok
  have seen : (w.showAt i).lookup j = some v :=
    lookup (w.distinct i) m
  apply avoid
  exact ⟨j,List.mem_map.mpr ⟨i,List.mem_finRange _,by simp only [read,seen,hit];rfl⟩⟩

theorem saved {x : Word q n} {k l : Nat} (advice : Fin a)
    (late : List (Fin q)) (paid : late.length ≤ l)
    (cover : ∀ i, i ∈ late ∨ (i,x i) ∈ w.showAt advice)
    (saving : l+k ≤ q) : w.Lucky k x := by
  let winners := (hits x (w.showAt advice)).map Prod.fst
  have all : List.finRange q ⊆ late ++ winners := by
    intro i _
    apply List.mem_append.mpr
    exact (cover i).imp_right (fun h =>
      List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨h,by simp⟩,rfl⟩)
  have b := (List.nodup_finRange q).length_le_of_subset all
  simp only [winners,List.length_finRange,List.length_append,List.length_map] at b
  exact ⟨advice,by omega⟩

end Wheel
end Accelerando.Embargo
