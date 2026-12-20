import Accelerando.Core.Worst

namespace Accelerando

/-- A fixed path is useful for lifting a particular decoded region. It
    is never a requirement on rivals. -/
structure Uniform {S T : Type} (p : Behavior S T) (c : Contract S) (path : T)
    : Prop extends Implements p c where
  only : ∀ {s t tr}, c.pre s → p.returns s t tr → tr = path

variable {S T U V R H M : Type} {p : Behavior S T} {q : Behavior S U}
    {c d : Contract S} {a : T} {b : U}

/-- Interpret additional trace information without modifying control
    flow, termination or the state observed by a caller. -/
def Behavior.annotate (q : Behavior S T) (f : T → U) : Behavior S U where
  returns s t r := ∃ tr, q.returns s t tr ∧ r = f tr
  fails := q.fails

theorem Uniform.annotate (h : Uniform p c a) (f : T → U) : Uniform (p.annotate f) c (f a) := by
  constructor
  · constructor
    · intro s valid
      obtain ⟨safe,t,r,ran⟩ := h.total s valid
      exact ⟨safe,t,f r,r,ran,rfl⟩
    rintro _ _ _ valid ⟨_,ran,_⟩
    exact h.result valid ran
  rintro _ _ _ valid ⟨_,ran,rfl⟩
  rw [h.only valid ran]

theorem Uniform.graph {run : S → S → T → Prop}
    (proof : ∀ s, c.pre s → ∃ t, run s t a ∧ c.post s t ∧
      ∀ u r, run s u r → t = u ∧ a = r) :
    Uniform (Behavior.graph run) c a := by
  constructor
  · apply Behavior.graph_implements
    intro s ok
    obtain ⟨t,h⟩ := proof s ok
    exact ⟨t,a,h⟩
  intro s t tr ok ran
  obtain ⟨_,_,_,unique⟩ := proof s ok
  exact (unique t tr ran).2.symm

theorem Uniform.seq {goal : Contract S} (left : Uniform p c a) (right : Uniform q d b)
    (join : T → U → V) (entry : ∀ s, goal.pre s → c.pre s)
    (handoff : ∀ s m, goal.pre s → c.post s m → d.pre m)
    (exit : ∀ s m t, goal.pre s → c.post s m → d.post m t → goal.post s t) :
    Uniform (p.seq q join) goal (join a b) := by
  refine ⟨left.toImplements.seq right.toImplements join entry handoff exit,?_⟩
  rintro s t _ ok ⟨m,_,_,ran,last,rfl⟩
  have start := entry s ok
  rw [left.only start ran, right.only (handoff s m ok (left.result start ran)) last]

theorem Uniform.ceiling {C : Type} [LE C] (h : Uniform p c a) {price : T → C}
    {hi : C} (bound : price a ≤ hi) : Ceiling c p price hi := by
  rintro _ ⟨_,_,ok,ran⟩
  rw [h.only ok ran]
  exact bound

def Contract.restrict (c : Contract S) (valid : S → Prop) : Contract S :=
  ⟨fun s => c.pre s ∧ valid s, c.post⟩

theorem Uniform.restrict (h : Uniform p c a) (valid : S → Prop) :
    Uniform p (c.restrict valid) a :=
  ⟨h.toImplements.weaken (fun _ ok => ok.1) (fun _ _ _ out => out),
    fun ok ran => h.only ok.1 ran⟩

/-- The entry view describes what a caller is owed. The exit view
    describes what it receives, including the actual continuation. -/
structure ABI (Registers View : Type) where
  ready : Registers → Prop
  expect : Registers → View
  observe : Registers → View

def ABI.protect (abi : ABI R H) (regs : S → R) (spec : Contract S) : Contract S where
  pre s := abi.ready (regs s) ∧ spec.pre s
  post s t := abi.observe (regs t) = abi.expect (regs s) ∧ spec.post s t

/-- The common case of an epilogue which leaves the payload untouched.
    Other interfaces can use 'protect' directly, e.g. for register results. -/
structure Call (Registers Payload : Type) where
  regs : Registers
  data : Payload

namespace ABI

variable (abi : ABI R H) (spec : Contract M)

def function : Contract (Call R M) := abi.protect Call.regs
  ⟨fun s => spec.pre s.data, fun s t => spec.post s.data t.data⟩

theorem preserves (regs : S → R) {c : Contract S} {see : S → V}
    (h : c.Determines see) :
    (abi.protect regs c).Determines (fun s => (abi.observe (regs s),see s)) :=
  fun first second => Prod.ext (first.1.trans second.1.symm) (h first.2 second.2)

theorem observes {see : M → V} (h : spec.Determines see) :
    (abi.function spec).Determines (fun s => (abi.observe s.regs,see s.data)) :=
  abi.preserves Call.regs (fun a b => h a b)

/-- A body may choose a different path on each input. Keep only the
    return obligations live across the seam, not every register. -/
def prepare (regs : S → R) (task : Contract S) : Contract S where
  pre := (abi.protect regs task).pre
  post s t := abi.ready (regs t) ∧ abi.expect (regs t) = abi.expect (regs s) ∧ task.post s t

def release (regs : S → R) (see : S → V) : Contract S where
  pre s := abi.ready (regs s)
  post s t := abi.observe (regs t) = abi.expect (regs s) ∧ see t = see s

theorem compose {W : Type} {regs : S → R} {see : S → W}
    (core : Implements p (abi.prepare regs c))
    (ret : Implements q (abi.release regs see)) (join : T → U → V)
    (keep : ∀ s m t, c.post s m → see t = see m → c.post s t) :
    Implements (p.seq q join) (abi.protect regs c) := by
  apply core.seq (goal := abi.protect regs c) ret join (fun _ h => h) (fun _ _ _ h => h.1)
  exact fun s m t _ mid last => ⟨last.1.trans mid.2.1,keep s m t mid.2.2 last.2⟩

theorem returning {W : Type} {regs : S → R} {want see : S → W} {legal : S → Prop}
    (core : Implements p (abi.prepare regs (.observing legal want see)))
    (ret : Implements q (abi.release regs see)) (join : T → U → V) :
    Implements (p.seq q join) (abi.protect regs (.observing legal want see)) :=
  abi.compose core ret join (fun _ _ _ result keep => keep.trans result)

def body : Contract (Call R M) := abi.prepare Call.regs
  ⟨fun s => spec.pre s.data, fun s t => spec.post s.data t.data⟩

def epilogue : Contract (Call R M) := abi.release Call.regs Call.data

variable {abi spec} {region : Behavior (Call R M) T} {suffix : Behavior (Call R M) U}

theorem lift (core : Uniform region (abi.body spec) a)
    (ret : Uniform suffix abi.epilogue b) (join : T → U → V) :
    Uniform (region.seq suffix join) (abi.function spec) (join a b) := by
  apply core.seq (goal := abi.function spec) ret join (fun _ h => h) (fun _ _ _ h => h.1)
  intro s m t _ mid last
  refine ⟨last.1.trans mid.2.1,?_⟩
  change spec.post s.data t.data
  rw [last.2]; exact mid.2.2

/-- The byte equality is a decoder for this one suffix, not a condition
    on the function contract or an obligation to return in a particular way. -/
def tail (bytes encoding : List Nat) (step : R → R) : Behavior (Call R M) Unit :=
  .graph fun s t _ => bytes = encoding ∧ t = {s with regs := step s.regs}

theorem tail_release {W : Type} (abi : ABI R H) (encoding : List Nat) (step : R → R)
    (resume : ∀ r, abi.ready r → abi.observe (step r) = abi.expect r)
    (see : Call R M → W) (keep : ∀ s, see {s with regs := step s.regs} = see s) :
    Uniform (tail encoding encoding step) (abi.release Call.regs see) () := by
  apply Uniform.graph
  intro s ok
  exact ⟨_,⟨rfl,rfl⟩,⟨resume _ ok,keep s⟩,fun _ _ h => ⟨h.2.symm,rfl⟩⟩

theorem tail_correct (abi : ABI R H) (encoding : List Nat) (step : R → R)
    (resume : ∀ r, abi.ready r → abi.observe (step r) = abi.expect r) :
    Uniform (tail encoding encoding step) (abi.epilogue (M := M)) () :=
  abi.tail_release encoding step resume Call.data (fun _ => rfl)

end ABI
end Accelerando
