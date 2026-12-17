import Accelerando.Models.Span

namespace Accelerando

private theorem history {S : Type} (init : S) (step : S → Nat → S)
    (inv : S → List Nat → Prop) (base : inv init [])
    (advance : ∀ s xs t, inv s xs → inv (step s t) (xs ++ [t])) (xs : List Nat) :
    inv (xs.foldl step init) xs := by
  suffices rev : ∀ ys : List Nat, inv (ys.reverse.foldl step init) ys.reverse by
    simpa using rev xs.reverse
  intro ys
  induction ys with
  | nil => exact base
  | cons h t ih => simpa using advance _ _ h ih

namespace Window

private def contents (w : Window) := List.replicate w.free 0 ++ w.front ++ w.back.reverse

private theorem shift (w : Window) (t : Nat) (ok : w.front = [] → w.back = []) :
    (w.push t).contents = w.contents.tail ++ [t] := by
  obtain ⟨free, front, back⟩ := w
  cases free <;> cases front with
  | nil =>
    have hb : back = [] := ok rfl
    simp [push, contents, hb, List.replicate_succ]
  | cons a as =>
    cases as <;> simp [push, contents, List.replicate_succ]

/-- A positive-depth ordered gate blocks until the kth previous sample.
    Zero padding covers the initial partial window. -/
theorem fifo (k : Nat) (pos : 0 < k) (xs : List Nat) :
    (xs.foldl push {free := k}).limit =
      ((List.replicate k 0 ++ xs).drop xs.length).headD 0 := by
  let inv := fun (w : Window) (ys : List Nat) =>
    (w.front = [] → w.back = []) ∧ w.contents = (List.replicate k 0 ++ ys).drop ys.length
  have step (w : Window) (ys : List Nat) (t : Nat) (h : inv w ys) :
      inv (w.push t) (ys ++ [t]) := by
    constructor
    · unfold push
      split <;> simp only <;> split <;> simp <;> assumption
    · rw [shift _ _ h.1, h.2, ← List.drop_one, List.drop_drop, List.length_append,
        List.length_singleton, ← List.append_assoc,
        List.drop_append_of_le_length (l₁ := List.replicate k 0 ++ ys) (by simp; omega)]
  obtain ⟨ok, eq⟩ := history ({free := k} : Window) push inv (by simp [inv, contents]) step xs
  rw [← eq]
  clear eq
  generalize xs.foldl push {free := k} = w at *
  obtain ⟨free, front, back⟩ := w
  cases free <;> cases front <;> simp_all [limit, contents, List.replicate_succ]

end Window

namespace Pending

private def put (x : Nat) (xs : List Nat) := (push ⟨1, xs⟩ x).times

private theorem put_cons (x y : Nat) (ys : List Nat) :
    put x (y::ys) = if x ≤ y then x::y::ys else y::put x ys := by rfl

private theorem sorted (x : Nat) (xs : List Nat) (order : xs.Pairwise (· ≤ ·)) :
    (put x xs).Pairwise (· ≤ ·) ∧ (put x xs).Perm (x::xs) := by
  induction xs with
  | nil => change [x].Pairwise _ ∧ [x].Perm [x]; simp
  | cons a as ih =>
    rw [put_cons]
    obtain ⟨head, rest⟩ := List.pairwise_cons.mp order
    split
    next h =>
      refine ⟨List.pairwise_cons.mpr ⟨?_, order⟩, .refl _⟩
      intro n hn
      rcases List.mem_cons.mp hn with rfl | later
      · exact h
      · exact Nat.le_trans h (head _ later)
    next h =>
      obtain ⟨ord, perm⟩ := ih rest
      refine ⟨List.pairwise_cons.mpr ⟨?_, ord⟩, (perm.cons a).trans (.swap _ _ _)⟩
      intro n hn
      rcases List.mem_cons.mp (perm.mem_iff.mp hn) with rfl | later
      · omega
      · exact head _ later

private def busy (t : Nat) (xs : List Nat) := (xs.filter (t < ·)).length

private theorem busy_cons (t a : Nat) (xs : List Nat) :
    busy t (a::xs) = busy t xs + (if t < a then 1 else 0) := by
  simp only [busy, List.filter_cons, decide_eq_true_eq]; split <;> simp

private theorem full {t a : Nat} {xs : List Nat} (h : t < a)
    (order : (a::xs).Pairwise (· ≤ ·)) : busy t (a::xs) = (a::xs).length := by
  unfold busy
  rw [List.filter_eq_self.mpr]
  intro b mem
  apply decide_eq_true
  rcases List.mem_cons.mp mem with rfl | later
  · exact h
  · exact Nat.lt_of_lt_of_le h (List.rel_of_pairwise_cons order later)

private def Tracks (k t : Nat) (p : Pending) (xs : List Nat) :=
  p.free + p.times.length = k ∧ p.times.Pairwise (· ≤ ·) ∧
  busy t p.times = min k (busy t xs)

private theorem next {k t : Nat} (pos : 0 < k) (p : Pending) (xs : List Nat) (x : Nat)
    (inv : Tracks k t p xs) : Tracks k t (p.push x) (xs ++ [x]) := by
  have add : busy t (xs ++ [x]) = busy t xs + (if t < x then 1 else 0) := by
    simp [busy, List.filter_cons]; split <;> simp
  have insert (ys : List Nat) (ord : ys.Pairwise (· ≤ ·)) :
      (put x ys).Pairwise (· ≤ ·) ∧ (put x ys).length = ys.length+1 ∧
      busy t (put x ys) = busy t ys + (if t < x then 1 else 0) := by
    obtain ⟨h, perm⟩ := sorted x ys ord
    exact ⟨h, perm.length_eq, (perm.filter _).length_eq.trans (busy_cons _ _ _)⟩
  obtain ⟨free, times⟩ := p
  obtain ⟨len, ord, count⟩ := inv
  simp only at len ord count
  have upper : busy t times ≤ times.length := List.length_filter_le _ _
  cases free with
  | succ n =>
    change Tracks k t ⟨n, put x times⟩ _
    obtain ⟨o, sz, num⟩ := insert times ord
    exact ⟨by simp; omega, o, by simp only [add, num]; split <;> omega⟩
  | zero =>
    cases times with
    | nil => simp at len; omega
    | cons a ys =>
      by_cases wasFull : t < a
      · have := full wasFull ord
        have saturated : k ≤ busy t xs := by omega
        by_cases keep : x ≤ a
        · rw [show push ⟨0,a::ys⟩ x = ⟨0,a::ys⟩ from if_pos keep]
          exact ⟨len, ord, by simp only [add]; omega⟩
        · rw [show push ⟨0,a::ys⟩ x = ⟨0,put x ys⟩ from if_neg keep]
          obtain ⟨o, sz, num⟩ := insert ys ord.tail
          rw [busy_cons, if_pos wasFull] at this
          simp only [List.length_cons] at len this
          exact ⟨by simp; omega, o, by simp only [num, add]; split <;> omega⟩
      · rw [busy_cons, if_neg wasFull] at count
        have : busy t ys ≤ ys.length := List.length_filter_le _ _
        simp only [List.length_cons] at len
        by_cases keep : x ≤ a
        · rw [show push ⟨0,a::ys⟩ x = ⟨0,a::ys⟩ from if_pos keep]
          exact ⟨len, ord, by simp only [busy_cons, add]; split <;> split <;> omega⟩
        · rw [show push ⟨0,a::ys⟩ x = ⟨0,put x ys⟩ from if_neg keep]
          obtain ⟨o, sz, num⟩ := insert ys ord.tail
          exact ⟨by simp; omega, o, by simp only [num, add]; split <;> omega⟩

/-- An unordered pool is blocked at t exactly when at least k prior
    completions are still outstanding, even with ties or overtaking. -/
theorem blocked (k : Nat) (pos : 0 < k) (xs : List Nat) (t : Nat) :
    t < (xs.foldl push {free := k}).limit ↔ k ≤ (xs.filter (t < ·)).length := by
  obtain ⟨len, ord, count⟩ := history ({free := k} : Pending) push (Tracks k t) (by simp [Tracks, busy]) (next pos) xs
  change _ ↔ k ≤ busy t xs
  generalize xs.foldl push {free := k} = p at *
  obtain ⟨free, times⟩ := p
  simp only at len ord count
  have upper : busy t times ≤ times.length := List.length_filter_le _ _
  cases free with
  | succ => simp [limit]; omega
  | zero =>
    cases times with
    | nil => simp at len; omega
    | cons a ys =>
      change t < a ↔ _
      constructor
      · intro h
        rw [full h ord] at count
        omega
      · intro h
        rw [busy_cons] at count
        have : busy t ys ≤ ys.length := List.length_filter_le _ _
        simp only [List.length_cons] at len
        split at count <;> omega

end Pending
end Accelerando
