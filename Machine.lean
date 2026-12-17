import Decode

namespace Rebuild
open Flint

structure State where
  ax : Nat
  di : Nat
  out : Memory
  ymm : Nat → Memory
  zero : Bool

private def source (x : Memory) (s : State) (src off : Nat) : Memory :=
  fun j => x (4096*src + (s.ax + off + j))

private def replace (s : State) (v : Nat) (y : Memory) :=
  {s with ymm := fun r => if r = v then y else s.ymm r}

private def write (s : State) (v off : Nat) : Memory :=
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

def Prefix (x : Memory) (s : State) (n : Nat) :=
  s.ax = n ∧ s.di = n ∧ ∀ j < n, s.out j = rebuild x j

private theorem lineSafe {x : Memory} {s : State} {n : Nat}
    (pre : Prefix x s n) (align : n % 64 = 0) (space : n + 64 ≤ 4096) : safe x s line := by
  obtain ⟨a, d, _⟩ := pre
  simp [line, safe, legal, advance, replace, a, d]
  omega

private theorem lineStep {x : Memory} {s : State} {n : Nat} (pre : Prefix x s n) :
    Prefix x (run x s line) (n+64) ∧ ((run x s line).zero = true ↔ n+64 = 4096) := by
  obtain ⟨a, d, old⟩ := pre
  simp [Prefix, run, line, advance, replace, write, source, a, d]
  intro j hj
  split
  · have h : n + 32 + (j - (n+32)) = j := by omega
    simp [h, rebuild]
  · split
    · have h : n + (j - n) = j := by omega
      simp [h, rebuild]
    · exact old j (by omega)

theorem allLines (x : Memory) (s : State) (n k : Nat) (pos : k > 0)
    (eq : n + 64*k = 4096) (pre : Prefix x s n) :
    ∃ t, Loop x line s k t ∧ Prefix x t 4096 := by
  induction k generalizing s n with
  | zero => contradiction
  | succ k ih =>
    have valid := lineSafe pre (by omega) (by omega)
    obtain ⟨next, z⟩ := lineStep pre
    by_cases h : k = 0
    · subst k
      have last : n+64 = 4096 := by omega
      exact ⟨_, .exit valid (z.mpr last), last ▸ next⟩
    · obtain ⟨t, tail, post⟩ := ih _ (n+64) (by omega) (by omega) next
      have nz : (run x s line).zero = false := by
        cases e : (run x s line).zero with
        | false => rfl
        | true => have := z.mp e; omega
      exact ⟨t, .taken valid nz tail, post⟩

def Executes (code : List Nat) (x : Memory) (s t : State) (c : Clock) : Prop :=
  ∃ first body count,
    decode code = some (first::body) ∧ first.insn = .clear ∧ backEdge body ∧
    legal s first ∧ Loop x body (advance x s first) count t ∧
    c = measure (service first :: (List.replicate count (body.map service)).flatten)

def Optimal (code : List Nat) : Prop :=
  ∀ x s, s.di = 0 → ∃ t c,
    Executes code x s t c ∧ (∀ i < 4096, t.out i = rebuild x i) ∧ c.cycles = 256 ∧
    ∀ {S : Type} {step : S → Action S} {start : S} {ids ops out},
      Solves step start → Exec step x start ids ops out → c.cycles ≤ (measure ops).cycles

theorem certify {code : List Nat} (image : decode code = some (init::line)) :
    Optimal code := by
  intro x s entry
  have pre : Prefix x (advance x s init) 0 := by simp [Prefix, advance, init, entry]
  obtain ⟨t, ran, _, _, out⟩ := allLines _ _ 0 64 (by decide) (by decide) pre
  refine ⟨t, forecast, ⟨init, line, 64, image, rfl, ?_, trivial, ran, rfl⟩,
    out, price.1, ?_⟩
  · simp [backEdge, line]
  · intro S step start ids ops output ok actual
    rw [price.1]
    exact bound ok actual

end Rebuild
