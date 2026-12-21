import Accelerando.ISA.AArch64.Decode
import Accelerando.ISA.Loop

namespace Accelerando.AArch64

abbrev Memory := Nat → BitVec 8

/-- The live parts of X0–X4 are offsets from the five distinct page
    bases. X5 is a natural number: SUBS may only run on a positive count. -/
structure State where
  offset : Nat → Nat
  left : Nat
  v : Nat → Memory
  out : Memory

def entry (s : State) := ∀ r ≤ 4, s.offset r = 0

def lane (width : Nat) (value : Memory) : Memory :=
  if width = 16 then value else fun j => if j < width then value j else 0

def source (x : Memory) (base atByte : Nat) : Memory :=
  fun j => x (4096 * (base - 1) + (atByte + j))

def replace (s : State) (d : Nat) (value : Memory) :=
  {s with v := fun r => if r = d then value else s.v r}

def write (out : Memory) (start width : Nat) (v : Memory) : Memory :=
  fun j => if start ≤ j ∧ j < start + width then v (j-start) else out j

def advance (x : Memory) (s : State) : Insn → State
  | .init count => {s with left := count}
  | .load w d b off => replace s d (lane w (source x b (s.offset b + off)))
  | .loadPair d t b off =>
    let start := s.offset b + off
    replace (replace s d (source x b start)) t (source x b (start+16))
  | .store w r b off => {s with out := write s.out (s.offset b + off) w (s.v r)}
  | .storePair d t b off =>
    let start := s.offset b + off
    {s with out := write (write s.out start 16 (s.v d)) (start+16) 16 (s.v t)}
  | .mix w d a b => replace s d (lane w (fun j => s.v a j ^^^ s.v b j))
  | .add r n => {s with offset := fun k => if k = r then s.offset k + n else s.offset k}
  | .dec => {s with left := s.left - 1}
  | .bne _ => s

def allowed (r : Nat) := r < 8 ∨ 16 ≤ r ∧ r < 32

def access (s : State) (b off width : Nat) :=
  (s.offset b + off) % width = 0 ∧ s.offset b + off + width ≤ 4096

def legal (s : State) : Insn → Prop
  | .init count => 0 < count ∧ count < 65536
  | .load w d b off => 1 ≤ b ∧ b ≤ 4 ∧ allowed d ∧ access s b off w
  | .loadPair d t b off => 1 ≤ b ∧ b ≤ 4 ∧ allowed d ∧ allowed t ∧ d ≠ t ∧ access s b off 32
  | .store w _ b off => b = 0 ∧ access s b off w
  | .storePair _ _ b off => b = 0 ∧ access s b off 32
  | .mix _ d _ _ => allowed d
  | .add r n => r ≤ 4 ∧ s.offset r + n ≤ 4096
  | .dec => 0 < s.left
  | .bne _ => True

def safe (x : Memory) (s : State) : List Insn → Prop
  | [] => True
  | i::is => legal s i ∧ safe x (advance x s i) is

def run (x : Memory) (body : List Insn) (s : State) := body.foldl (advance x) s

theorem run_append (x : Memory) (a b : List Insn) (s : State) :
    run x (a ++ b) s = run x b (run x a s) := List.foldl_append

theorem safe_append (x : Memory) (s : State) (a b : List Insn) :
    safe x s (a ++ b) ↔ safe x s a ∧ safe x (run x a s) b := by
  induction a generalizing s with
  | nil => simp [safe, run]
  | cons i is ih => simp [safe, ih, run, and_assoc]

/-- Only Z from the final SUBS is live at the branch. -/
def done (s : State) := s.left == 0

def Executes (code : List Nat) (x : Memory) (s t : State) (path : List Insn) :=
  ∃ p, program code = some p ∧ legal s (.init p.count) ∧
    ISA.Loop (fun u => safe x u p.body) (run x p.body) done
      (advance x s (.init p.count)) p.count t ∧ path = p.path

theorem Executes.unique {code : List Nat} {x : Memory} {s t u : State}
    {a b : List Insn} (left : Executes code x s t a) (right : Executes code x s u b) :
    a = b ∧ t = u := by
  obtain ⟨p, hp, _, first, rfl⟩ := left
  obtain ⟨q, hq, _, second, rfl⟩ := right
  obtain rfl := Option.some.inj (hp.symm.trans hq)
  exact ⟨rfl, (first.unique second).2⟩

end Accelerando.AArch64
