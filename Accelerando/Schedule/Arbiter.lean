import Accelerando.Schedule.Policy

namespace Accelerando.Joint.Arbiter

/-- Names come from the visible prefix, not the indices of a completed
    dependency graph. Issue is atomic within one alternative. -/
structure Request (R : Type) where
  needs : List Edge := []
  choices : List (Issue R)
  deriving Repr, DecidableEq

abbrev Offers (R : Type) := List (Request R)
abbrev Board (R : Type) := List (Nat × Slot R)

structure State (R : Type) where
  tick : Nat := 0
  waiting : Offers R := []
  board : Board R := []
  deriving Repr, DecidableEq

variable {R : Type}

/-- Back edges have to be unrolled into real names before presentation. -/
def ready (t : Nat) (seen : Board R) (e : Edge) :=
  (seen.lookup e.source).any (e.accepts .single t)

def stamp (t : Nat) (choice : Issue R) : Board R :=
  choice.map fun (i,r) => (i,⟨t,r⟩)

variable [DecidableEq R]

structure Scan (R : Type) where
  waiting : Offers R := []
  issued : Issue R := []
  board : Board R
  due : List (Draw R)

def reserve (t : Nat) (choice : Issue R) : List (Draw R) :=
  footprint .single ((stamp t choice).map Prod.snd)

def offer (cap : Supply R) (t : Nat) (s : Scan R) (q : Request R) : Scan R :=
  let take := if q.needs.all (ready t s.board) then
    q.choices.find? fun a => check cap (reserve t a ++ s.due)
    else none
  match take with
  | none => {s with waiting := s.waiting ++ [q]}
  | some a =>
    {s with issued := s.issued ++ a, board := stamp t a ++ s.board, due := reserve t a ++ s.due}

def round (cap : Supply R) (s : State R) (incoming : Offers R) : State R × Issue R :=
  let due := (footprint .single (s.board.map Prod.snd)).filter fun d => s.tick ≤ d.tick
  let initial : Scan R := {board := s.board,due}
  let last := (s.waiting ++ incoming).foldl (offer cap s.tick) initial
  (⟨s.tick + 1,last.waiting,last.board⟩,last.issued)

def controller (cap : Supply R) : Controller (Offers R) (State R) R :=
  ⟨{},round cap⟩

def feed (input : List (Offers R)) (t : Nat) := input[t]?.getD []

def after (cap : Supply R) (input : List (Offers R)) :=
  (controller cap).state (feed input)

theorem causal (cap : Supply R) {x y : List (Offers R)} {t : Nat}
    (same : ∀ k, k < t → feed x k = feed y k) : after cap x t = after cap y t :=
  (controller cap).past same

theorem time (cap : Supply R) (input : List (Offers R)) (n : Nat) :
    (after cap input n).tick = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) ih

def drained (cap : Supply R) (input : List (Offers R)) (t : Nat) :=
  input.length ≤ t ∧ (after cap input t).waiting = []

theorem fixed {cap : Supply R} {input : List (Offers R)} {t u : Nat}
    (finished : drained cap input t) (later : t ≤ u) :
    drained cap input u ∧ (after cap input u).board = (after cap input t).board := by
  induction later with
  | refl => exact ⟨finished,rfl⟩
  | @step k _ ih =>
    obtain ⟨⟨endOfInput,idle⟩,same⟩ := ih
    have empty : feed input k = [] := by simp [feed,List.getElem?_eq_none endOfInput]
    have step : after cap input (k+1) = (round cap (after cap input k) (feed input k)).1 :=
      rfl
    rw [empty] at step
    refine ⟨⟨by omega,?_⟩,?_⟩
    · simp [step,round,idle]
    simp [step,round,idle,same]

/-- The job order is for auditing only. It is deliberately absent
    from the arbiter's inputs. No accepted name may occur twice. -/
def collect (keys : List Nat) (b : Board R) : Option (Plan R) := do
  let plan ← keys.mapM fun i => b.lookup i
  if keys.Nodup ∧ keys.length = plan.length ∧ (keys.zip plan).Perm b then return plan else none

theorem accounted {keys : List Nat} {b : Board R} {p : Plan R} (h : collect keys b = some p) :
    keys.Nodup ∧ keys.length = p.length ∧ (keys.zip p).Perm b := by
  obtain ⟨u,_,tail⟩ := Option.bind_eq_some_iff.mp h
  split at tail
  · cases tail; assumption
  contradiction

structure Intake (T R : Type) where
  accepts : T → Bool := fun _ => true
  arrivals : T → List (Offers R)
  keys : T → List Nat

variable {T : Type} (m : Model T R) (a : Intake T R)

def result (x : T) (d : Nat) : Option (Plan R) :=
  let input := a.arrivals x
  let s := after m.supply input d
  if a.accepts x && decide (input.length ≤ d ∧ s.waiting = []) then
    collect (a.keys x) s.board else none

theorem stable {x : T} {p : Plan R} {t u : Nat}
    (ok : result m a x t = some p) (later : t ≤ u) : result m a x u = some p := by
  unfold result at ok ⊢
  dsimp only at ok ⊢
  split at ok
  · next drained =>
    obtain ⟨valid,idle⟩ := Bool.and_eq_true_iff.mp drained
    have ended := of_decide_eq_true idle
    obtain ⟨next,same⟩ := fixed ended later
    unfold Arbiter.drained at next
    rw [if_pos (Bool.and_eq_true_iff.mpr ⟨valid,decide_eq_true next⟩),same,ok]
  contradiction

def clock : Clock T where
  meets x d := ∃ p, result m a x d = some p ∧ Legal m.supply .single (m.lower x) p ∧ Done p d
  later := by
    rintro x u v ⟨p,ok,legal,within⟩ later
    exact ⟨p,stable m a ok later,legal,fun s h => Nat.le_trans (within s h) later⟩

theorem refinement : (clock m a).Refines m.clock := by
  rintro x d ⟨p,_,legal,within⟩
  exact ⟨p,legal,trivial,within⟩

def meets (x : T) (d : Nat) :=
  (result m a x d).any fun p => decide (Legal m.supply .single (m.lower x) p ∧ Done p d)

theorem meets_iff (x : T) (d : Nat) :
    meets m a x d ↔ (clock m a).meets x d := by
  unfold meets
  change _ ↔ ∃ p, result m a x d = some p ∧ _
  cases result m a x d <;> simp

end Accelerando.Joint.Arbiter
