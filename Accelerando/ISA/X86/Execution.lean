import Accelerando.ISA.X86.Decode

namespace Accelerando.X86

/-- The slice's base registers name disjoint pages in System V argument order. -/
abbrev Memory := Nat → BitVec 8

structure State where
  ax : Nat
  di : Nat
  out : Memory
  ymm : Nat → Memory
  zero : Bool

def source (x : Memory) (s : State) (src off : Nat) : Memory :=
  fun j => x (4096*src + (s.ax + off + j))

def replace (s : State) (v : Nat) (y : Memory) :=
  {s with ymm := fun r => if r = v then y else s.ymm r}

def write (s : State) (v off : Nat) : Memory :=
  let start := s.di + off
  fun j => if start ≤ j ∧ j < start + 32 then s.ymm v (j-start) else s.out j

-- Only the low 32 lanes of each YMM and the comparison's ZF are live.
def advance (x : Memory) (s : State) (i : Encoded) : State :=
  match i.insn with
  | .clear => {s with ax := 0, zero := true}
  | .load v src off => replace s v (source x s src off)
  | .mix v a src off => replace s v (fun j => s.ymm a j ^^^ source x s src off j)
  | .store v off => {s with out := write s v off}
  | .advance true n => {s with di := s.di+n, zero := false}
  | .advance false n => {s with ax := s.ax+n, zero := s.ax+n == 0}
  | .cmp n => {s with zero := s.ax == n}
  | .jne _ => s

def legal (s : State) (i : Encoded) : Prop :=
  match i.insn with
  | .load _ src off | .mix _ _ src off =>
    src < 4 ∧ (s.ax+off)%32 = 0 ∧ s.ax+off+32 ≤ 4096
  | .store _ off => (s.di+off)%32 = 0 ∧ s.di+off+32 ≤ 4096
  | .advance true n => s.di+n ≤ 4096
  | .advance false n => s.ax+n ≤ 4096
  | _ => True

def safe (x : Memory) (s : State) : List Encoded → Prop
  | [] => True
  | i::is => legal s i ∧ safe x (advance x s i) is

def run (x : Memory) (s : State) (body : List Encoded) :=
  body.foldl (advance x) s

def backEdge (body : List Encoded) : Prop :=
  body.getLast? = some ⟨.jne (body.map Encoded.size).sum, 2⟩ ∧
  body.dropLast.all (fun i => match i.insn with | .jne _ => false | _ => true)

inductive Loop (x : Memory) (body : List Encoded) : State → Nat → State → Prop where
  | exit {s} : safe x s body → (run x s body).zero = true →
      Loop x body s 1 (run x s body)
  | taken {s n t} : safe x s body → (run x s body).zero = false →
      Loop x body (run x s body) n t → Loop x body s (n+1) t

def Executes (code : List Nat) (x : Memory) (s t : State) (trace : List Encoded) : Prop :=
  ∃ first body count,
    decode code = some (first::body) ∧ first.insn = .clear ∧ backEdge body ∧
    legal s first ∧ Loop x body (advance x s first) count t ∧
    trace = first :: (List.replicate count body).flatten

theorem Loop.unique {x : Memory} {body : List Encoded} {s t u : State} {n m : Nat}
    (a : Loop x body s n t) (b : Loop x body s m u) : n = m ∧ t = u := by
  induction a generalizing u m with
  | exit _ eq =>
    cases b with
    | exit => exact ⟨rfl, rfl⟩
    | taken _ nz => simp [eq] at nz
  | taken _ nz _ ih =>
    cases b with
    | exit _ eq => simp [eq] at nz
    | taken _ _ later =>
      obtain ⟨rfl, rfl⟩ := ih later
      exact ⟨rfl, rfl⟩

theorem Executes.unique {code : List Nat} {x : Memory} {s t u : State}
    {tr tr' : List Encoded} (a : Executes code x s t tr) (b : Executes code x s u tr') :
    tr = tr' ∧ t = u := by
  obtain ⟨_, _, _, h, _, _, _, left, rfl⟩ := a
  obtain ⟨_, _, _, g, _, _, _, right, rfl⟩ := b
  obtain ⟨rfl, rfl⟩ := List.cons.inj (Option.some.inj (h.symm.trans g))
  obtain ⟨rfl, rfl⟩ := left.unique right
  exact ⟨rfl, rfl⟩

end Accelerando.X86
