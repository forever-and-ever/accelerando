import Std

namespace Accelerando

/-- A bounded FIFO of service keys. Unlike an LRU stack, repeats occupy slots. -/
structure Recent (K : Type) where
  history : List K := []
  hits : Nat := 0

namespace Recent
variable {K : Type} [DecidableEq K]

def push (depth : Nat) (s : Recent K) (key : K) : Recent K :=
  ⟨(key :: s.history).take depth, s.hits + (s.history.contains key).toNat⟩

def count (depth : Nat) (keys : List K) :=
  (keys.foldl (push depth) {}).hits

theorem history_eq (depth : Nat) (keys : List K) :
    (keys.foldl (push depth) {}).history = keys.reverse.take depth := by
  rw [← List.reverse_reverse keys]
  generalize keys.reverse = xs
  rw [List.reverse_reverse]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      push, ih]
    cases depth with
    | zero => simp
    | succ n => simp [List.take_take, Nat.min_eq_left]

theorem next (depth : Nat) (keys : List K) (key : K) :
    count depth (keys ++ [key]) = count depth keys +
      ((keys.reverse.take depth).contains key).toNat := by
  simp only [count, List.foldl_append, List.foldl_cons, List.foldl_nil, push, history_eq]

end Recent
end Accelerando
