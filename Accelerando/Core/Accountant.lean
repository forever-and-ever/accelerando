import Accelerando.Core.Valuation

namespace Accelerando

/-- Read-only output tape. Reusing the score to select a transition
    would create uncounted state. -/
structure Accountant (X S : Type) where
  next : S → X → S
  fee : S → X → Nat

namespace Accountant
variable {X S T Y : Type} (a : Accountant X S)

def run (s : S) (xs : List X) := xs.foldl a.next s

def cost (s : S) : List X → Nat
  | [] => 0
  | x::xs => a.fee s x + cost (a.next s x) xs

def issue (f : X → Nat → Y) (s : S) : List X → List Y
  | [] => []
  | x::xs => f x (a.fee s x) :: issue f (a.next s x) xs

theorem cost_append (s : S) (xs ys : List X) :
    a.cost s (xs++ys) = a.cost s xs + a.cost (a.run s xs) ys := by
  induction xs generalizing s with
  | nil => simp [cost,run]
  | cons x xs ih => simp only [List.cons_append,cost,ih,run,List.foldl_cons,Nat.add_assoc]

theorem issue_append (f : X → Nat → Y) (s : S) (xs ys : List X) :
    a.issue f s (xs++ys) = a.issue f s xs ++ a.issue f (a.run s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,issue,ih,run,List.foldl_cons]

/-- Sum a projection on lowered operations, including the history-dependent fee. -/
theorem debit (f : X → Nat → Y) (read : Y → Nat) (base : X → Nat)
    (each : ∀ s x, read (f x (a.fee s x)) = base x + a.fee s x)
    (s : S) (xs : List X) :
    ((a.issue f s xs).map read).sum = (xs.map base).sum + a.cost s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [issue,List.map_cons,List.sum_cons,cost,each,ih]
    omega

/-- A machine comparison may store credit on the *product* of
    unlike state spaces. -/
def compare (b : Accountant X T) : Move (S × T) := fun s t w c =>
  ∃ x, t = (a.next s.1 x,b.next s.2 x) ∧ w = a.fee s.1 x ∧ c = b.fee s.2 x

theorem path (b : Accountant X T) (s : S) (t : T) (xs : List X) :
    (a.compare b).Path (s,t) (a.run s xs,b.run t xs) (a.cost s xs) (b.cost t xs) := by
  induction xs generalizing s t with
  | nil => exact .empty _
  | cons x xs ih => exact .step ⟨x,rfl,rfl,rfl⟩ (ih _ _)

def Accurate (truth : List X → Nat) (s : S) (p q : Nat) :=
  ∃ d B : Nat, 0 < d ∧ ∀ xs,
    a.cost s xs*q ≤ truth xs*(p*d)+B ∧ truth xs*(q*d) ≤ a.cost s xs*p+B

def Reach (s t : S) := ∃ xs, a.run s xs = t

theorem reach (s : S) : a.Reach s s := ⟨[],rfl⟩

theorem more {s t : S} (h : a.Reach s t) (xs : List X) : a.Reach s (a.run t xs) := by
  obtain ⟨ys,rfl⟩ := h
  exact ⟨ys++xs,List.foldl_append⟩

theorem beats {s : S} {xs : List X} (cycle : a.run s xs = s) (n : Nat) :
    a.cost s (List.replicate n xs).flatten = n*a.cost s xs := by
  induction n with
  | zero => rw [Nat.zero_mul];rfl
  | succ n ih => rw [List.replicate_succ,List.flatten_cons,cost_append,cycle,ih,Nat.succ_mul,Nat.add_comm]

/-- Product simulation. Relating only the reachable part of the product
    can make a price comparison possible. -/
structure Simulation (b : Accountant X T) (p q : Nat) (link : S → T → Prop)
    (φ : S → T → Nat) : Prop where
  preserves : ∀ s t, link s t → ∀ x, link (a.next s x) (b.next t x)
  drift : ∀ s t, link s t → ∀ x,
    a.fee s x*p + φ (a.next s x) (b.next t x) ≤ b.fee t x*q + φ s t

namespace Simulation
variable {a} {b : Accountant X T} {p q : Nat} {link : S → T → Prop} {φ : S → T → Nat}
  {s : S} {t : T}

theorem valid (f : a.Simulation b p q link φ) (h : link s t) (xs) :
    link (a.run s xs) (b.run t xs) ∧
    a.cost s xs*p + φ (a.run s xs) (b.run t xs) ≤ b.cost t xs*q + φ s t := by
  induction xs generalizing s t with
  | nil => simpa [cost,run] using h
  | cons x xs ih =>
    obtain ⟨later,tail⟩ := ih (f.preserves s t h x)
    refine ⟨later,?_⟩
    have := f.drift s t h x
    rw [cost,cost,Nat.add_mul,Nat.add_mul]
    simp only [run,List.foldl_cons] at tail ⊢
    omega

theorem stationary (f : a.Simulation b p q link φ) (h : link s t) (xs)
    (first : a.run s xs = s) (second : b.run t xs = t) :
    a.cost s xs*p ≤ b.cost t xs*q := by
  have := (f.valid h xs).2
  rw [first,second] at this
  exact Nat.le_of_add_le_add_right this

end Simulation

end Accountant
end Accelerando
