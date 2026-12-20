import Accelerando.Schedule.Links

namespace Accelerando.Palette
open Joint

/-- Two independent duals on the same schedule, before and after the
    frontier at which an input can still be processed. -/
structure Cut (C R : Type) where
  deadline : Nat
  first : Nat
  transit : C → Nat
  tail : C → Nat := fun _ => 0
  exception : C → Bool := fun _ => false
  probes : List (Price R)
  emissions : List (Price R)

namespace Cut
variable {C R V K J : Type} {a : Alphabet C V} {m : Fabric C R} {b : Cut C R}
    {path : Path C} {x : K → V} {l : Ledger K J V}

def early (b : Cut C R) (f : C) (s : Slot R) :=
  s.finish + b.transit f + 2 ≤ b.deadline

instance {f : C} {s : Slot R} : Decidable (b.early f s) :=
  inferInstanceAs (Decidable (s.finish + b.transit f + 2 ≤ b.deadline))

def paid [DecidableEq R] (b : Cut C R) (a : Alphabet C V) (f : C) (s : Slot R) : Prop :=
  match a.role f with
  | .probe w => b.first ≤ s.route.duration ∧ (b.early f s → w ≤ bill .single b.probes s)
  | .emit w => (if s.start < b.first then 1 else w) ≤ bill .single b.emissions s
  | _ => True

instance [DecidableEq R] {f : C} {s : Slot R} : Decidable (b.paid a f s) :=
  by unfold paid; cases a.role f <;> infer_instance

structure Transmits (b : Cut C R) (a : Alphabet C V) (m : Fabric C R) : Prop where
  choice : ∀ f, a.role f = .choice → b.tail f = 0
  slack : ∀ f, b.tail f ≤ b.transit f + 1
  live : ∀ f g r, r ∈ m.routes g → b.exception g = false → ∀ w, a.role g = .emit w →
    1 + b.tail f ≤ m.lag f g + r.duration
  process : ∀ f g r, r ∈ m.routes g → (∀ w, a.role g ≠ .emit w) →
    1 + b.transit f ≤ m.lag f g + r.duration + b.tail g

structure Valid [DecidableEq R] (b : Cut C R) (a : Alphabet C V) (m : Fabric C R) : Prop
    extends Transmits b a m where
  route : ∀ f s, s.route ∈ m.routes f → s.finish ≤ b.deadline → b.paid a f s

theorem Valid.rebudget [DecidableEq R] (valid : b.Valid a m) (supply : Supply R) :
    b.Valid a {m with supply} :=
  ⟨⟨valid.choice,valid.slack,valid.live,valid.process⟩,valid.route⟩

theorem route_of_check [DecidableEq R]
    (test : ∀ f, ∀ r ∈ m.routes f, ∀ t ∈ List.range (b.deadline+1),
      (Slot.mk t r).finish ≤ b.deadline → b.paid a f ⟨t,r⟩) :
    ∀ f s, s.route ∈ m.routes f → s.finish ≤ b.deadline → b.paid a f s := by
  rintro f ⟨t,r⟩ mem done
  exact test f r mem t (List.mem_range.mpr (by simp [Slot.finish] at done; omega)) done

def observed (b : Cut C R) (a : Alphabet C V) (path : Path C) (l : Ledger K J V)
    (i : Nat) (s : Slot R) : List K :=
  match path[i]? with
  | none => []
  | some n =>
    match a.role n.form with
    | .probe _ => if b.early n.form s then l.keys i else []
    | _ => []

def candidates (b : Cut C R) (a : Alphabet C V) (path : Path C)
    (l : Ledger K J V) (x : K → V) (d : J) (i : Nat) (s : Slot R) : List V :=
  match path[i]? with
  | none => []
  | some n =>
    match a.role n.form with
    | .emit w =>
      if s.start < b.first then [l.data i x ((l.select i x d).getD 0)]
      else (List.range w).map (l.data i x)
    | _ => []

def escapes (b : Cut C R) (a : Alphabet C V) (path : Path C) (l : Ledger K J V)
    (y : K → V) (i : Nat) (_ : Slot R) : List J :=
  match path[i]? with
  | none => []
  | some n =>
    match a.role n.form with
    | .emit _ => if b.exception n.form then l.targets i y else []
    | _ => []

def colors (b : Cut C R) (a : Alphabet C V) (path : Path C)
    (l : Ledger K J V) (x : K → V) (plan : Plan R) (d : J) :=
  l.initial d :: collect plan (b.candidates a path l x d)

variable [DecidableEq R] {plan : Plan R} {i : Nat} {n : Node C} {s : Slot R}
    (v : b.Valid a m) (h : b.Transmits a m) (run : m.Run path plan b.deadline) (law : Local a path x l)

include v run in
theorem tariff (node : path[i]? = some n) (slot : plan[i]? = some s) :
    b.paid a n.form s := by
  have ok := run.valid node slot
  exact v.route _ _ ok.1 ok.2.2.1

include v run law in
theorem fewKeys : (collect plan (b.observed a path l)).length ≤ cost b.probes m.supply := by
  apply run.legal.collect_le
  intro j t found
  obtain ⟨op,get⟩ := run.named found
  have paid := tariff v run get found
  simp only [observed,get]
  cases role : a.role op.form <;> try exact Nat.zero_le _
  simp only [Cut.paid,role] at paid
  by_cases h : b.early op.form t
  · simpa only [h,if_true] using Nat.le_trans (law.read get role).1 (paid.2 h)
  simp [h]

include v run in
theorem fewColors (l : Ledger K J V) (x : K → V) (d : J) :
    (b.colors a path l x plan d).length ≤ cost b.emissions m.supply + 1 := by
  apply Nat.add_le_add_right _ 1
  apply run.legal.collect_le
  intro j t found
  obtain ⟨op,get⟩ := run.named found
  have paid := tariff v run get found
  simp only [candidates,get]
  cases role : a.role op.form <;> try exact Nat.zero_le _
  simp only [Cut.paid,role] at paid
  by_cases h : t.start < b.first <;> simpa [h] using paid

include v run law in
theorem before (y : K → V) (node : path[i]? = some n) (slot : plan[i]? = some s)
    (earlyStart : s.start < b.first) : Agree l.signal x y n.refs := by
  suffices ∀ k, s.start ≤ k → Agree l.signal x y n.refs from this s.start (Nat.le_refl _)
  intro k
  induction k generalizing i n s with
  | zero =>
    intro le j mem
    obtain ⟨src,t,get,found,lt⟩ := (run.valid node slot).2.2.2 _ mem
    have := (run.valid get found).2.1
    omega
  | succ k ih =>
    intro le j mem
    obtain ⟨src,t,get,found,lt⟩ := (run.valid node slot).2.2.2 _ mem
    have pos := (run.valid get found).2.1
    refine law.react get (fun w role => ?_) _ (ih get found (by omega) (by omega))
    have h := tariff v run get found
    simp only [paid,role] at h
    unfold Slot.finish at *
    omega

include h run in
theorem aperture (node : path[i]? = some n) (slot : plan[i]? = some s)
    {j : Nat} (mem : j ∈ n.refs) :
    ∃ src t, path[j]? = some src ∧ plan[j]? = some t ∧
      t.finish < s.finish ∧
      (b.exception n.form = false → ∀ w, a.role n.form = .emit w →
        t.finish + b.tail src.form < b.deadline) ∧
      ((∀ w, a.role n.form ≠ .emit w) → s.finish + b.tail n.form < b.deadline →
        b.early src.form t) := by
  have ok := run.valid node slot
  obtain ⟨src,t,get,found,lt⟩ := ok.2.2.2 _ mem
  have gap := h.live src.form n.form _ ok.1
  refine ⟨src,t,get,found,by omega,?_,?_⟩
  · intro regular w kind
    have := gap regular w kind
    unfold Slot.finish at *
    omega
  intro gate live
  have cross := h.process src.form n.form _ ok.1 gate
  unfold early
  unfold Slot.finish at *
  omega

include h in
omit [DecidableEq R] in
theorem usable {f : C} {t : Slot R} (earlyEnough : b.early f t) :
    t.finish + b.tail f < b.deadline := by
  unfold early at earlyEnough
  have := h.slack f
  omega

include h run law in
theorem stable {y : K → V} (same : ∀ k ∈ collect plan (b.observed a path l), x k = y k)
    (node : path[i]? = some n) (slot : plan[i]? = some s)
    (live : s.finish + b.tail n.form < b.deadline) (useful : b.early n.form s) :
    l.signal i x = l.signal i y := by
  suffices ∀ k, s.finish ≤ k → l.signal i x = l.signal i y from this _ (Nat.le_refl _)
  intro k
  induction k generalizing i n s with
  | zero =>
    intro h
    have := (run.valid node slot).2.1
    omega
  | succ k ih =>
    intro le
    by_cases write : ∃ w, a.role n.form = .emit w
    · obtain ⟨_,kind⟩ := write
      exact law.inactive node kind y
    have parents : Agree l.signal x y n.refs := by
      intro j mem
      obtain ⟨src,t,get,found,lt,_,early⟩ := aperture h run node slot mem
      have active := early (not_exists.mp write) live
      exact ih get found (usable h active) active (by omega)
    by_cases read : ∃ w, a.role n.form = .probe w
    · obtain ⟨w,kind⟩ := read
      apply ((law.read node kind).2 y parents).1
      intro key mem
      apply same
      apply mem_collect slot
      simpa only [observed,node,kind,if_pos useful] using mem
    exact law.react node (not_exists.mp read) _ parents

include h run law in
theorem parents {y : K → V} (same : ∀ k ∈ collect plan (b.observed a path l), x k = y k)
    (node : path[i]? = some n) (slot : plan[i]? = some s)
    (live : s.finish + b.tail n.form < b.deadline) (gate : ∀ w, a.role n.form ≠ .emit w) :
    Agree l.signal x y n.refs := by
  intro j mem
  obtain ⟨_,_,get,found,_,_,early⟩ := aperture h run node slot mem
  exact stable h run law same get found (usable h (early gate live)) (early gate live)

include h run law in
theorem controls {y : K → V} (same : ∀ k ∈ collect plan (b.observed a path l), x k = y k) :
    SameChoices a path l x y := by
  intro j op get choice
  obtain ⟨z,next,after,uses⟩ := law.branch get choice
  obtain ⟨t,found⟩ := run.scheduled after
  obtain ⟨src,u,pick,placed,lt,_,_⟩ := aperture h run after found uses
  rw [get,Option.some.injEq] at pick
  subst src
  have live : u.finish + b.tail op.form < b.deadline := by
    rw [h.choice _ choice,Nat.add_zero]
    exact Nat.lt_of_lt_of_le lt (run.valid after found).2.2.1
  exact law.react get (by simp [choice]) _ (parents h run law same get placed live (by simp [choice]))

include h run law in
theorem payload {y : K → V} (same : ∀ k ∈ collect plan (b.observed a path l), x k = y k)
    {j w z : Nat} {op : Node C} {t : Slot R}
    (get : path[j]? = some op) (found : plan[j]? = some t)
    (kind : a.role op.form = .emit w) (lt : z < w)
    (timely : b.exception op.form = false ∨ ∀ f, t.start + b.tail f < b.deadline) :
    l.data j y z = l.data j x z ∨ Literal a y (l.data j y z) := by
  rcases law.lane get kind z lt with fix | ⟨k,mem,r,wire⟩
  · exact .inl (fix y)
  rw [wire,wire]
  obtain ⟨src,u,pick,placed,_,live,_⟩ := aperture h run get found mem
  by_cases hide : ∃ w, a.role src.form = .emit w
  · obtain ⟨_,isStore⟩ := hide
    exact .inl (congrFun (law.inactive pick isStore y).symm r)
  have enough : u.finish + b.tail src.form < b.deadline := by
    rcases timely with regular | spare
    · exact live regular w kind
    obtain ⟨_,_,chosen,atSlot,lag⟩ := (run.valid get found).2.2.2 _ mem
    rw [placed,Option.some.injEq] at atSlot
    subst u
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right _ _) lag) _)
      (spare _)
  have eq := parents h run law same pick placed enough (not_exists.mp hide)
  by_cases read : ∃ n, a.role src.form = .probe n
  · obtain ⟨_,probeKind⟩ := read
    exact ((law.read pick probeKind).2 y eq).2 r
  exact .inl (congrFun (law.react pick (not_exists.mp read) y eq).symm r)

include v run law in
theorem alternatives {y : K → V} (same : ∀ k ∈ collect plan (b.observed a path l), x k = y k)
    {d : J} {value : V} (offered : Offered a path l y d value) :
    d ∈ collect plan (b.escapes a path l y) ∨
      value ∈ b.colors a path l x plan d ∨ Literal a y value := by
  rcases offered with base | ⟨j,op,w,z,get,kind,lt,target,rfl⟩
  · exact .inr (.inl (List.mem_cons.mpr (.inl base)))
  obtain ⟨t,found⟩ := run.scheduled get
  by_cases exceptional : b.exception op.form = true
  · left
    apply mem_collect found
    simpa [escapes,get,kind,exceptional] using (law.width get kind y).2 d z target
  right
  have regular : b.exception op.form = false := Bool.eq_false_iff.mpr exceptional
  have data := payload v.toTransmits run law same get found kind lt (.inl regular)
  rcases data with old | literal
  · left
    apply List.mem_cons_of_mem
    apply mem_collect found
    rw [old]
    by_cases first : t.start < b.first
    · have eq := law.address get kind y (before v run law y get found first)
      simp [candidates,get,kind,first,eq,target]
    simp only [candidates,get,kind,if_neg first]
    exact List.mem_map.mpr ⟨_,List.mem_range.mpr lt,rfl⟩
  exact Or.inr literal

variable {S : Type} {c : Contract S} {answer : (K → V) → J → V}

include v run law in
theorem required (plain : ∀ f, b.exception f = false) (e : Experiment c answer) {T : Type} {p : Behavior S T} (ok : Implements p c)
    (replay : ∀ y, SameChoices a path l x y →
      ∃ u r, p.returns (e.start y) u r ∧ e.extract u = result a path l y)
    {keys : List K} (distinct : keys.Nodup)
    (force : ∀ k ∈ keys, Variety a answer x k (cost b.emissions m.supply + 2)) :
    keys.length ≤ (collect plan (b.observed a path l)).length := by
  apply distinct.length_le_of_subset
  intro k mem
  apply Classical.byContradiction
  intro miss
  apply (force k mem).excludes _ (fun j => Nat.lt_succ_of_le (fewColors v run l x j))
  intro y varies j
  have agree : ∀ z ∈ collect plan (b.observed a path l), x z = y z :=
    fun z read => varies z (fun eq => miss (eq ▸ read))
  obtain ⟨u,r,ret,out⟩ := replay y (controls v.toTransmits run law agree)
  rw [← e.result y u (ok.result (e.legal y) ret),out]
  apply (alternatives v run law agree (offered _ _ _ _ _)).resolve_left
  intro hit
  obtain ⟨⟨s,i⟩,_,mem⟩ := List.mem_flatMap.mp hit
  simp only [escapes] at mem
  split at mem <;> try contradiction
  split at mem <;> simp [plain] at mem

include v in
theorem excludes (plain : ∀ f, b.exception f = false) (e : Experiment c answer) (x : K → V) (keys : List K) (distinct : keys.Nodup)
    (large : cost b.probes m.supply < keys.length)
    (force : ∀ k ∈ keys, Variety a answer x k (cost b.emissions m.supply + 2)) :
    m.model.clock.Exclusion c (Accounts e a x) (b.deadline + 1) := by
  intro p allowed ok _
  obtain ⟨t,tr,ran⟩ := (ok.total _ (e.legal x)).2
  refine ⟨tr,⟨_,_,e.legal x,ran⟩,?_⟩
  intro d fits
  apply Nat.le_of_not_lt
  intro early
  have meet := m.model.clock.later fits (Nat.le_of_lt_succ early)
  obtain ⟨schedule,legal,_,done⟩ := meet
  have sched : m.Run tr schedule b.deadline := ⟨legal,done⟩
  obtain ⟨ledger,account,_,replay⟩ := allowed _ _ ran
  exact Nat.not_le_of_gt large (Nat.le_trans (required v sched account plain e ok replay distinct force)
    (fewKeys v sched account))

end Cut
end Accelerando.Palette
