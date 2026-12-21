import Std

namespace Accelerando.Grams
variable {X Y : Type}

/-- Histories run backwards; a gauge sees the previous history and
    the current letter. Reverse indexing does not lose information. -/
def read (f : List X → X → Nat) (h : List X) : List X → Nat
  | [] => 0
  | x :: xs => f h x + read f (x::h) xs

def clip (j : Nat) (f : List X → X → Nat) (h : List X) (x : X) := f (h.take j) x

def full (j : Nat) (f : List X → X → Nat) (h : List X) (x : X) :=
  if j ≤ h.length then clip j f h x else 0

/-- Equal multiplicity of every full window at every width through k.
    Testing all weights includes the indicator of any particular word. -/
def Same (k : Nat) (xs ys : List X) :=
  ∀ j < k, ∀ f, read (full j f) [] xs = read (full j f) [] ys

variable {xs ys : List X} {k j : Nat} {f : List X → X → Nat}

theorem add (f : List X → X → Nat) (h xs ys : List X) :
    read f h (xs++ys) = read f h xs + read f (xs.reverse ++ h) ys := by
  induction xs generalizing h with
  | nil => simp [read]
  | cons x xs ih => simp [read,ih,Nat.add_assoc]

theorem congr (eq : ∀ h x, f h x = clip j f h x) (xs h : List X) :
    read f h xs = read (clip j f) h xs := by
  exact congrArg (fun g => read g h xs) (funext fun a => funext (eq a))

private theorem trim (j : Nat) (f : List X → X → Nat) (xs h : List X) :
    read (clip (j+1) f) h xs + read (full (j+1) (clip j f)) h xs =
      read (clip j f) h xs + read (full (j+1) f) h xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    have step : clip (j+1) f h x + full (j+1) (clip j f) h x =
        clip j f h x + full (j+1) f h x := by
      by_cases yes : j+1 ≤ h.length
      · simp [full,yes,clip,List.take_take,Nat.min_eq_left (Nat.le_succ j),Nat.add_comm]
      simp [full,yes,clip,List.take_of_length_le (show h.length ≤ j by omega),
        List.take_of_length_le (show h.length ≤ j+1 by omega)]
    simp only [read]
    specialize ih (x::h)
    omega

/-- Short initial windows are recoverable by subtraction: remove
    what the next longer windows already contributed. -/
theorem Same.clipEq (same : Same k xs ys) (lt : j < k) (f : List X → X → Nat) :
    read (clip j f) [] xs = read (clip j f) [] ys := by
  induction j with
  | zero =>
    have eq : full 0 f = clip 0 f := by funext h x; simp [full]
    rw [← eq];exact same _ lt _
  | succ j ih =>
    have a := trim j f xs []
    have b := trim j f ys []
    rw [same _ lt _,same _ lt _,ih (by omega)] at a
    omega

theorem Same.observe (same : Same k xs ys) (lt : j < k)
    (locality : ∀ h x, f h x = f (h.take j) x) : read f [] xs = read f [] ys :=
  (congr locality _ _).trans ((same.clipEq lt f).trans (congr locality _ _).symm)

private theorem take (h h' : List X) (eq : List.take j h = List.take j h') (x : X) :
    (x::h).take j = (x::h').take j := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [List.take_succ_cons,List.take_succ_cons]
    simpa [List.take_take,Nat.min_eq_left (Nat.le_succ j)] using congrArg (List.take j) eq

theorem prior {h h' : List X} (eq : h.take j = h'.take j) (xs : List X) :
    read (full j f) h xs = read (full j f) h' xs := by
  induction xs generalizing h h' with
  | nil => rfl
  | cons x xs ih =>
    have matchSize : j ≤ h.length ↔ j ≤ h'.length := by
      have := congrArg List.length eq
      simp only [List.length_take] at this
      omega
    rw [read,read,ih (take h h' eq x)]
    simp [full,clip,matchSize,eq]

/-- Splice arbitrary blocks that return the observer to the same
    context. This includes the two external boundaries of a function. -/
theorem switch (lead tail : List X) (part : Y → List X)
    (h : List X) (start : lead.reverse.take k = h.take k)
    (loop : ∀ b, ((part b).reverse ++ h).take k = h.take k)
    {u v : List Y} (order : u.Perm v) :
    Same (k+1) (lead ++ u.flatMap part ++ tail) (lead ++ v.flatMap part ++ tail) := by
  intro j hj f
  have small {l r : List X} (same : l.take k = r.take k) : l.take j = r.take j := by
    simpa [List.take_take,Nat.min_eq_left (show j ≤ k by omega)] using congrArg (List.take j) same
  have cost (ws : List Y) : read (full j f) h (ws.flatMap part ++ tail) =
      (ws.map (fun b => read (full j f) h (part b))).sum + read (full j f) h tail := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      rw [List.flatMap_cons,List.append_assoc,add,prior (small (loop w)),ih]
      simp [Nat.add_assoc]
  simp only [List.append_assoc,add (full j f) [] lead,List.append_nil,prior (small start),cost]
  rw [(order.map (fun b => read (full j f) h (part b))).sum_nat]

end Accelerando.Grams
