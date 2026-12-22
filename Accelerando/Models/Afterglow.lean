import Accelerando.Core.Accountant

namespace Accelerando.Afterglow

/-- A reset followed by H metered events at a premium.
    Time is in units of competing service, not wall ticks. -/
def next (H s : Nat) (reset : Bool) := if reset then H else s-1

def tick (s : Nat) (reset : Bool) := if reset || s == 0 then 1 else 2

def meter (H : Nat) : Accountant Bool Nat := ⟨next H,tick⟩

def lag (H : Nat) (w : List Bool) := (meter H).run 0 w
def price (H : Nat) (w : List Bool) := (meter H).cost (lag H w) w

variable {H s i : Nat} {w : List Bool}

/-- A single traversal from zero gives a stationary state. -/
theorem reset (H : Nat) (w : List Bool) (i : Nat) :
    (meter H).run i w = lag H w ∨ lag H w = 0 := by
  induction w generalizing i with
  | nil => exact .inr rfl
  | cons b w ih =>
    cases b
    · exact ih (i-1)
    · exact .inl rfl

theorem stable (H : Nat) (w : List Bool) : (meter H).run (lag H w) w = lag H w := by
  rcases reset H w (lag H w) with h|h
  · exact h
  conv => lhs; arg 2; rw [h]
  rfl

theorem ceiling (xs) (top : s ≤ H) : (meter H).run s xs ≤ H := by
  induction xs generalizing s with
  | nil => exact top
  | cons x xs ih => apply ih; simp [meter,next]; split <;> omega

theorem bound (H : Nat) (w : List Bool) : lag H w ≤ H := ceiling _ (Nat.zero_le _)

/-- Change only the starting point. The periodic state is insensitive
    to the choice of name for the first event. -/
theorem turn (H : Nat) (a b : List Bool) :
    (meter H).run (lag H (a++b)) a = lag H (b++a) := by
  by_cases nil : lag H a = 0
  · unfold lag Accountant.run at *
    rw [List.foldl_append,List.foldl_append,nil]
  have all (i) := (reset H a i).resolve_right nil
  rw [all]
  exact (all ((meter H).run 0 b)).symm.trans (List.foldl_append.symm)

theorem rotate (H : Nat) (a b : List Bool) :
    price H (a++b) = price H (b++a) := by
  rw [price,price,Accountant.cost_append,Accountant.cost_append,turn,turn,Nat.add_comm]

theorem minimum (H i : Nat) (w : List Bool) : w.length ≤ (meter H).cost i w := by
  induction w generalizing i with
  | nil => exact Nat.le_refl _
  | cons b w ih =>
    have := ih (next H i b)
    rw [Accountant.cost,List.length_cons]
    change _ ≤ tick i b + (meter H).cost (next H i b) w
    unfold tick;split <;> omega

theorem singles (H s n : Nat) :
    (meter H).cost s (List.replicate n false) = n + min n s ∧
    (meter H).run s (List.replicate n false) = s-n := by
  induction n generalizing s with
  | zero => simp [Accountant.run,Accountant.cost]
  | succ n ih =>
    rw [List.replicate_succ]
    obtain ⟨c,f⟩ := ih (s-1)
    change tick s false + (meter H).cost (s-1) _ = _ ∧ (meter H).run (s-1) _ = _
    rw [c,f]
    simp only [tick,Bool.false_or,beq_iff_eq]
    split <;> omega

def pulse (n : Nat) := true :: List.replicate n false

theorem gap (H s n : Nat) (w : List Bool) :
    (meter H).cost s (pulse n ++ w) = 1+n+min n H+(meter H).cost (H-n) w := by
  change 1 + (meter H).cost H (List.replicate n false ++ w) = _
  rw [Accountant.cost_append,(singles H H n).1,(singles H H n).2]
  omega

theorem ripple (H n s : Nat) : (meter H).cost s (List.replicate n (pulse H)).flatten = n*(2*H+1) := by
  revert s
  induction n with
  | zero => intro s; simp [Accountant.cost]
  | succ n ih =>
    intro s
    rw [List.replicate_succ,List.flatten_cons,gap,ih,Nat.succ_mul n]
    omega

theorem ring (H n : Nat) : price H (List.replicate n (pulse H)).flatten = n*(2*H+1) := ripple ..

theorem never (H n : Nat) : price H (List.replicate n false) = n := by
  rw [price,lag,(singles ..).2,(singles ..).1];omega

theorem pairs (H s n : Nat) : (meter H).cost s (List.replicate n true) = n := by
  revert s
  induction n with
  | zero => intro _;rfl
  | succ n ih =>
    intro s
    rw [List.replicate_succ,Accountant.cost,ih]
    change 1+n = _
    omega

theorem always (H n : Nat) : price H (List.replicate n true) = n := pairs ..

end Accelerando.Afterglow
