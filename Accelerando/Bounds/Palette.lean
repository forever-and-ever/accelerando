import Accelerando.Bounds.Experiment

namespace Accelerando.Palette

/-- The byte alphabet, instruction vocabulary and resource types need
    not be shared across uses of the same lower bound. -/
inductive Role where
  | probe (width : Nat)
  | compute
  | choice
  | emit (width : Nat)
  | leave
  deriving DecidableEq, Repr

structure Node (C : Type) where
  form : C
  refs : List Nat := []
  deriving DecidableEq, Repr

abbrev Path (C : Type) := List (Node C)

structure Alphabet (C V : Type) where
  role : C → Role
  extra : List V := []

/-- A single observed path. A signal packet can be arbitrarily large.
    A destination selector gives the lane offered to that cell, if any. -/
structure Ledger (K J V : Type) where
  keys : Nat → List K
  signal : Nat → (K → V) → Nat → V
  select : Nat → (K → V) → J → Option Nat
  data : Nat → (K → V) → Nat → V
  initial : J → V
  targets : Nat → (K → V) → List J

variable {C K J V S : Type}

def Literal (a : Alphabet C V) (y : K → V) (v : V) :=
  v ∈ a.extra ∨ ∃ k, y k = v

def Agree (f : Nat → (K → V) → Nat → V) (x y : K → V) (refs : List Nat) :=
  ∀ i ∈ refs, f i x = f i y

/-- Neither schedules nor a desired cost figure occur in the interpreter. -/
structure Local (a : Alphabet C V) (path : Path C) (x : K → V) (l : Ledger K J V) : Prop where
  read : ∀ {i : Nat} {n w}, path[i]? = some n → a.role n.form = .probe w →
    (l.keys i).length ≤ w ∧ ∀ y, Agree l.signal x y n.refs →
      ((∀ k ∈ l.keys i, x k = y k) → l.signal i x = l.signal i y) ∧
      ∀ b, l.signal i y b = l.signal i x b ∨ Literal a y (l.signal i y b)
  react : ∀ {i : Nat} {n}, path[i]? = some n → (∀ w, a.role n.form ≠ .probe w) →
    ∀ y, Agree l.signal x y n.refs → l.signal i x = l.signal i y
  inactive : ∀ {i : Nat} {n w}, path[i]? = some n → a.role n.form = .emit w →
    ∀ y, l.signal i x = l.signal i y
  branch : ∀ {i : Nat} {n}, path[i]? = some n → a.role n.form = .choice →
    ∃ (j : Nat), ∃ m, path[j]? = some m ∧ i ∈ m.refs
  address : ∀ {i : Nat} {n w}, path[i]? = some n → a.role n.form = .emit w →
    ∀ y, Agree l.signal x y n.refs → l.select i x = l.select i y
  width : ∀ {i : Nat} {n w}, path[i]? = some n → a.role n.form = .emit w →
    ∀ y, (l.targets i y).length ≤ w ∧ ∀ d b, l.select i y d = some b → d ∈ l.targets i y
  lane : ∀ {i : Nat} {n w}, path[i]? = some n → a.role n.form = .emit w →
    ∀ b, b < w → (∀ y, l.data i y b = l.data i x b) ∨
      ∃ j ∈ n.refs, ∃ r, ∀ y, l.data i y b = l.signal j y r

def SameChoices (a : Alphabet C V) (path : Path C) (l : Ledger K J V) (x y : K → V) :=
  ∀ (i : Nat) n, path[i]? = some n → a.role n.form = .choice → l.signal i x = l.signal i y

def Offered (a : Alphabet C V) (path : Path C) (l : Ledger K J V)
    (y : K → V) (d : J) (v : V) :=
  v = l.initial d ∨ ∃ (i : Nat), ∃ n w b, path[i]? = some n ∧ a.role n.form = .emit w ∧
    b < w ∧ l.select i y d = some b ∧ v = l.data i y b

def offer (a : Alphabet C V) (l : Ledger K J V) (y : K → V) (d : J)
    (event : Node C × Nat) : Option V := do
  let .emit w := a.role event.1.form | none
  let b ← l.select event.2 y d
  guard (b < w)
  return l.data event.2 y b

def result (a : Alphabet C V) (path : Path C) (l : Ledger K J V) (y : K → V) (d : J) :=
  (path.zipIdx.reverse.filterMap (offer a l y d)).headD (l.initial d)

theorem offered (a : Alphabet C V) (path : Path C) (l : Ledger K J V) (y : K → V) (d : J) :
    Offered a path l y d (result a path l y d) := by
  unfold result
  cases h : path.zipIdx.reverse.filterMap (offer a l y d) with
  | nil => exact .inl rfl
  | cons v rest =>
    right
    obtain ⟨⟨n,i⟩,mem,hit⟩ := List.mem_filterMap.mp
      (show v ∈ path.zipIdx.reverse.filterMap (offer a l y d) by rw [h]; exact List.mem_cons_self)
    have atNode : path[i]? = some n := List.mem_zipIdx_iff_getElem?.mp (List.mem_reverse.mp mem)
    cases kind : a.role n.form <;> simp [offer,kind] at hit
    cases pick : l.select i y d with
    | none => simp [pick] at hit
    | some b =>
      rename_i w
      by_cases ok : b < w
      · exact ⟨i,n,w,b,atNode,kind,ok,pick,by simpa [pick,guard,ok] using hit.symm⟩
      simp [pick,guard,ok] at hit
      have : none = some v := hit
      contradiction

variable {c : Contract S} {answer : (K → V) → J → V}

def Accounts (e : Experiment c answer) (a : Alphabet C V) (x : K → V)
    (p : Behavior S (Path C)) :=
  ∀ t path, p.returns (e.start x) t path → ∃ l : Ledger K J V, Local a path x l ∧
    l.initial = e.extract (e.start x) ∧ ∀ y, SameChoices a path l x y →
      ∃ u r, p.returns (e.start y) u r ∧ e.extract u = result a path l y

/-- Holding all other keys fixed, one destination must be able to take
    many distinct values which cannot be copied out of the new input. -/
def Variety (a : Alphabet C V) (answer : (K → V) → J → V) (x : K → V)
    (k : K) (count : Nat) :=
  ∃ d vs, List.Nodup vs ∧ count ≤ vs.length ∧ ∀ v ∈ vs,
    ∃ y, (∀ j, j ≠ k → x j = y j) ∧ answer y d = v ∧ ¬Literal a y v

theorem Variety.excludes {a : Alphabet C V} {x : K → V} {k : K} {count : Nat}
    (h : Variety a answer x k count) (palette : J → List V)
    (small : ∀ d, (palette d).length < count)
    (cover : ∀ y, (∀ j, j ≠ k → x j = y j) → ∀ d,
      answer y d ∈ palette d ∨ Literal a y (answer y d)) : False := by
  obtain ⟨d,vs,unique,size,all⟩ := h
  apply Nat.not_le_of_gt (small d)
  apply Nat.le_trans size
  apply unique.length_le_of_subset
  intro v mem
  obtain ⟨y,same,eq,novel⟩ := all v mem
  have choice := cover y same d
  rw [eq] at choice
  exact choice.resolve_right novel

end Accelerando.Palette
