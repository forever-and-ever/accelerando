import Std

namespace Accelerando

structure Contract (State : Type) where
  pre : State → Prop
  post : State → State → Prop

/-- Failure reports the existence of a losing maximal path, including
    an unsafe prefix, fault, stuck state or divergence. It does not
    disappear when the same entry can also return successfully. -/
structure Behavior (State Trace : Type) where
  returns : State → State → Trace → Prop
  fails : State → Prop

variable {S T U V O : Type}

/-- Only the exit observation, not the entire machine state, is specified. -/
def Contract.observing (pre : S → Prop) (expect observe : S → O) : Contract S :=
  ⟨pre, fun s t => observe t = expect s⟩

def Behavior.Total (p : Behavior S T) (s : S) :=
  ¬p.fails s ∧ ∃ t tr, p.returns s t tr

structure Implements (p : Behavior S T) (c : Contract S) : Prop where
  total : ∀ s, c.pre s → p.Total s
  result : ∀ {s t tr}, c.pre s → p.returns s t tr → c.post s t

variable {p : Behavior S T} {q : Behavior S U} {c d : Contract S}

/-- For a deterministic partial semantics only. The graph must describe
    the whole execution; missing or ambiguous results count as failure. -/
def Behavior.graph (run : S → S → T → Prop) : Behavior S T where
  returns := run
  fails s := ¬∃ t tr, run s t tr ∧ ∀ u r, run s u r → t = u ∧ tr = r

theorem Behavior.graph_implements {run : S → S → T → Prop}
    (proof : ∀ s, c.pre s → ∃ t tr, run s t tr ∧ c.post s t ∧
      ∀ u r, run s u r → t = u ∧ tr = r) :
    Implements (Behavior.graph run) c := by
  constructor
  · intro s ok
    obtain ⟨t,tr,ran,_,only⟩ := proof s ok
    exact ⟨fun bad => bad ⟨t,tr,ran,only⟩, t,tr,ran⟩
  · intro s u r ok other
    obtain ⟨t,_,_,out,only⟩ := proof s ok
    exact (only u r other).1 ▸ out

theorem Implements.weaken (h : Implements p c) (entry : ∀ s, d.pre s → c.pre s)
    (exit : ∀ s t, d.pre s → c.post s t → d.post s t) : Implements p d :=
  ⟨fun s ok => h.total s (entry s ok),
   fun ok ran => exit _ _ ok (h.result (entry _ ok) ran)⟩

/-- The join is on traces, not prices. Missing behavior on even one
    reachable intermediate state loses the entire composition. -/
def Behavior.seq (p : Behavior S T) (q : Behavior S U) (join : T → U → V) :
    Behavior S V where
  returns s t tr := ∃ m a b, p.returns s m a ∧ q.returns m t b ∧ tr = join a b
  fails s := ¬p.Total s ∨ ∃ m a, p.returns s m a ∧ ¬q.Total m

theorem Implements.seq {goal : Contract S} (left : Implements p c) (right : Implements q d)
    (join : T → U → V) (entry : ∀ s, goal.pre s → c.pre s)
    (handoff : ∀ s m, goal.pre s → c.post s m → d.pre m)
    (exit : ∀ s m t, goal.pre s → c.post s m → d.post m t → goal.post s t) :
    Implements (p.seq q join) goal := by
  constructor
  · intro s ok
    have fst := left.total s (entry s ok)
    have next := fun m a (ran : p.returns s m a) =>
      right.total m (handoff s m ok (left.result (entry s ok) ran))
    constructor
    · rintro (bad | ⟨m,a,ran,bad⟩)
      · exact bad fst
      · exact bad (next m a ran)
    obtain ⟨m,a,ran⟩ := fst.2
    obtain ⟨t,b,last⟩ := (next m a ran).2
    exact ⟨t,join a b,m,a,b,ran,last,rfl⟩
  · rintro s t _ ok ⟨m,_,_,ran,last,_⟩
    have mid := left.result (entry s ok) ran
    exact exit s m t ok mid (right.result (handoff s m ok mid) last)

/-- A relational postcondition need not determine all observations. -/
def Contract.Determines (c : Contract S) (see : S → O) :=
  ∀ {s t u}, c.post s t → c.post s u → see t = see u

theorem Contract.observing_determines (pre : S → Prop) (expect see : S → O) :
    (Contract.observing pre expect see).Determines see :=
  fun left right => Eq.trans left (Eq.symm right)

/-- Safety and termination are part of interchangeability. Only the
    caller's view must match, not the trace or scratch state. -/
def Agree (legal : S → Prop) (see : S → O) (p : Behavior S T) (q : Behavior S U) :=
  ∀ s, legal s → p.Total s ∧ q.Total s ∧
    ∀ t u a b, p.returns s t a → q.returns s u b → see t = see u

theorem Implements.agree {see : S → O} (left : Implements p c) (right : Implements q c)
    (visible : c.Determines see) : Agree c.pre see p q :=
  fun s ok => ⟨left.total s ok,right.total s ok,fun _ _ _ _ first second =>
    visible (left.result ok first) (right.result ok second)⟩

end Accelerando
