import Accelerando.Bounds.Deadline
import Accelerando.Schedule.Train

namespace Accelerando.Palette
open Joint

def Role.bytesIn : Role → Nat
  | .probe w => w
  | _ => 0

def Role.bytesOut : Role → Nat
  | .emit w => w
  | _ => 0

variable {C R V K J S : Type} {a : Alphabet C V} {m : Fabric C R} {b : Cut C R}
    {path : Path C} {x : K → V} {l : Ledger K J V} {plan : Plan R}
    {c : Contract S} {answer : (K → V) → J → V} {e : Experiment c answer}
    {T : Type} {p : Behavior S T} {d : Nat}

def work (charge : C → Nat) (path : Path C) := demand (charge ∘ Node.form) path

theorem work_le {f g : C → Nat} (path : Path C) (le : ∀ c, f c ≤ g c) :
    work f path ≤ work g path := by
  apply demand_le rfl
  intro i n r h k
  obtain rfl := Option.some.inj (h.symm.trans k)
  exact le _

theorem work_add (f g : C → Nat) (path : Path C) :
    work (fun x => f x + g x) path = work f path + work g path := by
  induction path with
  | nil => rfl
  | cons n ns ih =>
    simp only [work,demand,Function.comp_apply,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem work_scale (k : Nat) (f : C → Nat) (path : Path C) :
    work (fun x => k * f x) path = k * work f path := by
  induction path with
  | nil => simp [work,demand]
  | cons n ns ih =>
    simp only [work,demand,Function.comp_apply,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
    rw [ih]

def reads (a : Alphabet C V) (l : Ledger K J V) (n : Node C) (i : Nat) : List K :=
  match a.role n.form with
  | .probe _ => l.keys i
  | _ => []

def writes (a : Alphabet C V) (l : Ledger K J V) (x : K → V) (n : Node C) (i : Nat) : List J :=
  match a.role n.form with
  | .emit _ => l.targets i x
  | _ => []

def inventory {A : Type} (path : Path C) (f : Node C → Nat → List A) :=
  path.zipIdx.flatMap fun (n,i) => f n i

theorem inventory_le {A : Type} (f : Node C → Nat → List A) (charge : C → Nat)
    (point : ∀ (i : Nat) n, path[i]? = some n → (f n i).length ≤ charge n.form) :
    (inventory path f).length ≤ work charge path := by
  unfold inventory
  rw [List.length_flatMap]
  apply demand_le (by simp)
  intro i p n h get
  simp only [List.getElem?_zipIdx,get,Option.map_some,Option.some.injEq,Nat.zero_add] at h
  subst p
  exact point _ _ get

def Fixed (path : Path C) (l : Ledger K J V) (x y : K → V) :=
  ∀ (i : Nat) n, path[i]? = some n → l.signal i x = l.signal i y

theorem Fixed.result_eq {y : K → V} (same : Fixed path l x y)
    (law : Local a path x l)
    (refs : ∀ (i : Nat) n, path[i]? = some n → ∀ j ∈ n.refs, ∃ src, path[j]? = some src) : result a path l x = result a path l y := by
  funext cell
  have agree : ∀ z ∈ path.zipIdx.reverse, offer a l x cell z = offer a l y cell z := by
    rintro ⟨n,i⟩ mem
    have get : path[i]? = some n := List.mem_zipIdx_iff_getElem?.mp (List.mem_reverse.mp mem)
    cases role : a.role n.form <;> try simp [offer,role]
    rename_i w
    have parents : Agree l.signal x y n.refs := by
      intro j use
      obtain ⟨src,there⟩ := refs _ _ get _ use
      exact same _ _ there
    have addr := law.address get role y parents
    simp only [addr]
    cases pick : l.select i y cell with
    | none => rfl
    | some lane =>
      by_cases ok : lane < w
      · have eq : l.data i y lane = l.data i x lane := by
          rcases law.lane get role lane ok with const | ⟨j,used,b,wire⟩
          · exact const _
          rw [wire,wire,parents j used]
        simp [guard,ok,eq]
      simp [guard,ok]
      rfl
  unfold result
  suffices ∀ zs : List (Node C × Nat),
      (∀ z ∈ zs, offer a l x cell z = offer a l y cell z) →
      zs.filterMap (offer a l x cell) = zs.filterMap (offer a l y cell) by
    rw [this _ agree]
  intro zs
  induction zs with
  | nil => exact fun _ => rfl
  | cons z zs ih =>
    rw [List.forall_mem_cons]
    rintro ⟨head,tail⟩
    rw [List.filterMap_cons,List.filterMap_cons,head,ih tail]

variable [DecidableEq R]

theorem Fabric.Run.allKeys (run : m.Run path plan d) (law : Local a path x l)
    {y : K → V} (agree : ∀ k ∈ inventory path (reads a l), x k = y k) : Fixed path l x y := by
  intro i n get
  obtain ⟨s,slot⟩ := run.scheduled get
  suffices ∀ t, s.finish ≤ t → l.signal i x = l.signal i y from this _ (Nat.le_refl _)
  intro t
  induction t generalizing i n s with
  | zero =>
    intro le
    have := (run.valid get slot).2.1
    omega
  | succ t ih =>
    intro le
    have ok := run.valid get slot
    have parents : Agree l.signal x y n.refs := by
      intro j used
      obtain ⟨src,u,h,found,lt⟩ := ok.2.2.2 _ used
      exact ih _ _ h _ found (by omega)
    by_cases read : ∃ w, a.role n.form = .probe w
    · obtain ⟨w,kind⟩ := read
      apply ((law.read get kind).2 y parents).1
      intro k mem
      apply agree
      apply List.mem_flatMap.mpr
      exact ⟨(n,i),List.mem_zipIdx_iff_getElem?.mpr get,by simpa [reads,kind] using mem⟩
    exact law.react get (not_exists.mp read) _ parents

theorem Fabric.Run.necessary (run : m.Run path plan d) (law : Local a path x l)
    (init : l.initial = e.extract (e.start x))
    (ok : Implements p c)
    (replay : ∀ y, SameChoices a path l x y →
      ∃ u r, p.returns (e.start y) u r ∧ e.extract u = result a path l y) :
    DeterminesAt (fun z j => z j) answer x (inventory path (reads a l)) ∧
    ∀ j, e.extract (e.start x) j ≠ answer x j → j ∈ inventory path (writes a l x) := by
  have eq : ∀ y, SameChoices a path l x y → answer y = result a path l y := by
    intro y choices
    obtain ⟨u,r,ran,out⟩ := replay y choices
    exact (e.result y _ (ok.result (e.legal y) ran)).symm.trans out
  have start := eq x (fun _ _ _ _ => rfl)
  constructor
  · have det : DeterminesAt (fun z k => z k) answer x (inventory path (reads a l)) := by
      intro y agree
      have fixed := run.allKeys law agree
      have refs : ∀ (i : Nat) n, path[i]? = some n → ∀ j ∈ n.refs, ∃ src, path[j]? = some src := by
        intro i n node j used
        obtain ⟨s,found⟩ := run.scheduled node
        obtain ⟨src,_,get,_⟩ := (run.valid node found).2.2.2 j used
        exact ⟨src,get⟩
      rw [start,eq y (fun i n get _ => fixed i n get),fixed.result_eq law refs]
    exact det
  · intro j changed
    have h := offered a path l x j
    rw [← start] at h
    rcases h with old | ⟨i,n,w,b,get,kind,_,pick,_⟩
    · rw [init] at old
      exact False.elim (changed old.symm)
    exact List.mem_flatMap.mpr ⟨(n,i),List.mem_zipIdx_iff_getElem?.mpr get,
      by simpa [writes,kind] using (law.width get kind x).2 j b pick⟩

theorem Fabric.Run.traffic (run : m.Run path plan d) (law : Local a path x l)
    (init : l.initial = e.extract (e.start x))
    (ok : Implements p c)
    (replay : ∀ y, SameChoices a path l x y →
      ∃ u r, p.returns (e.start y) u r ∧ e.extract u = result a path l y)
    {keys : List K} (distinct : keys.Nodup)
    (essential : ∀ k ∈ keys, EssentialAt (fun z j => z j) answer x k)
    {cells : List J} (unique : cells.Nodup)
    (changed : ∀ j ∈ cells, e.extract (e.start x) j ≠ answer x j) :
    keys.length ≤ work (fun f => (a.role f).bytesIn) path ∧
    cells.length ≤ work (fun f => (a.role f).bytesOut) path := by
  obtain ⟨det,target⟩ := run.necessary law init ok replay
  constructor
  · apply Nat.le_trans (det.count distinct essential)
    apply inventory_le
    intro i n get
    unfold reads
    cases kind : a.role n.form <;> try exact Nat.le_refl _
    exact (law.read get kind).1
  · apply Nat.le_trans (unique.length_le_of_subset fun j mem => target _ (changed j mem))
    apply inventory_le
    intro i n get
    unfold writes
    cases kind : a.role n.form <;> try exact Nat.le_refl _
    exact (law.width get kind x).1

theorem Cut.keyWork (run : m.Run path plan b.deadline) (law : Local a path x l)
    (weight : C → Nat) (pays : ∀ f s w, a.role f = .probe w → s.route ∈ m.routes f →
      b.early f s → w ≤ weight f) :
    (collect plan (b.observed a path l)).length ≤ work weight path := by
  unfold collect
  rw [List.length_flatMap]
  apply demand_le (by simp [run.size])
  intro i z n atSlot get
  obtain ⟨s,sl⟩ := run.scheduled get
  simp only [List.getElem?_zipIdx,sl,Option.map_some,Nat.zero_add,Option.some.injEq] at atSlot
  subst z
  simp only [Cut.observed,get]
  cases role : a.role n.form <;> try exact Nat.zero_le _
  by_cases h : b.early n.form s
  · simpa only [h,if_true,Function.comp_apply] using Nat.le_trans (law.read get role).1
      (pays _ _ _ role (run.valid get sl).1 h)
  simp [h]

/-- A local reservation floor counts against every train size, even
    when each copy chooses a different route and issue order. -/
theorem Fabric.capacity (r : R) (rate : Nat) (charge : C → Nat)
    (supply : ∀ t, m.supply r t ≤ rate)
    (pays : ∀ f s, s.route ∈ m.routes f → charge f ≤ meter r s)
    {per : Nat} {batch : Train R}
    (h : Repeats m.supply (m.model.lower path) per batch) :
    batch.length * work charge path ≤ per * rate := by
  apply h.capacity r rate _ supply
  intro ps mem
  have ok := h.copies ps mem
  have size : ps.length = path.length := by simpa [Fabric.model] using ok.length
  apply demand_le size.symm
  intro i n s get slot
  obtain ⟨j,eq,allows,_⟩ := ok.slot slot
  simp only [Fabric.model,List.getElem?_map,List.getElem?_zipIdx,get,Option.map_some,
    Option.some.injEq] at eq
  subst j
  exact pays _ _ (of_decide_eq_true (Bool.and_eq_true_iff.mp allows).1).1

/-- This certificate has no dependence on the scheduler: every listed key,
    prepared value or exceptional destination is paid for by a path event. -/
def Spill (answer : (K → V) → J → V) (a : Alphabet C V) (x : K → V)
    (early prepared exceptions : Nat) :=
  ∃ (ks : List K) (values : List V), ks.length ≤ early ∧ values.length ≤ prepared + 1 ∧
    ∀ y, (∀ k ∈ ks, x k = y k) → ∃ late : List J, late.length ≤ exceptions ∧
      ∀ j, j ∈ late ∨ answer y j ∈ values ∨ Literal a y (answer y j)

def exceptional (a : Alphabet C V) (b : Cut C R) (f : C) : Nat :=
  if b.exception f then (a.role f).bytesOut else 0

theorem Cut.spill (v : b.Valid a m) (run : m.Run path plan b.deadline) (law : Local a path x l)
    (start : b.first = 0)
    (initial : ∃ value, ∀ j, l.initial j = value)
    (e : Experiment c answer) (ok : Implements p c)
    (replay : ∀ y, SameChoices a path l x y →
      ∃ u r, p.returns (e.start y) u r ∧ e.extract u = result a path l y)
    (weight : C → Nat) (pays : ∀ f s w, a.role f = .probe w → s.route ∈ m.routes f →
      b.early f s → w ≤ weight f) :
    Spill answer a x (work weight path) (work (fun f => (a.role f).bytesOut) path)
      (work (exceptional a b) path) := by
  obtain ⟨initial,same⟩ := initial
  let lanes (i : Nat) (_ : Slot R) :=
    match path[i]? with
    | none => []
    | some n => (List.range (a.role n.form).bytesOut).map (l.data i x)
  refine ⟨_,initial :: collect plan lanes,b.keyWork run law weight pays,?_,?_⟩
  · apply Nat.add_le_add_right _ 1
    rw [collect,List.length_flatMap]
    apply demand_le (by simp [run.size])
    intro i z n atSlot get
    obtain ⟨s,sl⟩ := run.scheduled get
    simp only [List.getElem?_zipIdx,sl,Option.map_some,Nat.zero_add,Option.some.injEq] at atSlot
    subst z
    simp [lanes,get]
  intro y agree
  obtain ⟨u,r,ret,out⟩ := replay y (b.controls v.toTransmits run law agree)
  refine ⟨collect plan (b.escapes a path l y),?_,?_⟩
  · rw [collect,List.length_flatMap]
    apply demand_le (by simp [run.size])
    intro i z n atSlot get
    obtain ⟨s,sl⟩ := run.scheduled get
    simp only [List.getElem?_zipIdx,sl,Option.map_some,Nat.zero_add,Option.some.injEq] at atSlot
    subst z
    simp only [escapes,get,Function.comp_apply,exceptional]
    cases kind : a.role n.form <;> try exact Nat.zero_le _
    by_cases paid : b.exception n.form = true
    · simpa [paid, Role.bytesOut] using (law.width get kind y).1
    simp [paid]
  intro j
  have align : b.candidates a path l x j = lanes := by
    funext i s
    unfold candidates
    cases node : path[i]? with
    | none => simp [lanes,node]
    | some op =>
      cases form : a.role op.form <;> simp [lanes,node,form,Role.bytesOut,start]
  rw [← e.result y _ (ok.result (e.legal y) ret),out]
  simpa only [Cut.colors,same,align] using
    alternatives v run law agree (offered a path l y j)

end Accelerando.Palette
