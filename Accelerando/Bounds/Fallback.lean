import Accelerando.Bounds.Service

namespace Accelerando.Palette
open Joint

/-- In a last-writer-wins list an arbitrary number of fixed offers
    contributes at most one value. The list is newest first. -/
theorem fallback {E Y V : Type} (xs : List E) (offer : Y → E → Option V)
    (base : V) (allowed : Y → Prop) (rare : Y → V → Prop)
    (split : ∀ e ∈ xs, (∃ value, ∀ y, allowed y → offer y e = value) ∨
      ∀ y, allowed y → ∀ v, offer y e = some v → rare y v) :
    ∃ old, ∀ y, allowed y → let z := (xs.filterMap (offer y)).headD base
                           z = old ∨ rare y z := by
  induction xs with
  | nil => exact ⟨base,fun _ _ => .inl rfl⟩
  | cons e tail ih =>
    rw [List.forall_mem_cons] at split
    obtain ⟨old,rest⟩ := ih split.2
    rcases split.1 with ⟨_ | v,same⟩ | other
    · refine ⟨old,fun y hy => ?_⟩
      simpa only [List.filterMap_cons,same y hy] using rest y hy
    · exact ⟨v,fun y hy => by simp [same y hy]⟩
    refine ⟨old,fun y hy => ?_⟩
    cases kind : offer y e with
    | none => simpa only [List.filterMap_cons,kind] using rest y hy
    | some v => simp only [List.filterMap_cons,kind]; exact .inr (other y hy _ kind)

def Residue {C V K J : Type} (a : Alphabet C V) (answer : (K → V) → J → V)
    (x : K → V) (seen : List K) (colors exceptions : Nat) :=
  ∃ stock : J → List V, (∀ j, (stock j).length ≤ colors) ∧
    ∀ y, (∀ k ∈ seen, x k = y k) → ∃ late : List J, late.length ≤ exceptions ∧
      ∀ j, j ∈ late ∨ answer y j ∈ stock j ∨ Literal a y (answer y j)

namespace Cut
variable {C R V K J : Type} {a : Alphabet C V} {m : Fabric C R}
    {path : Path C} {x : K → V} {l : Ledger K J V}

def stock (a : Alphabet C V) (path : Path C) (l : Ledger K J V) (x : K → V)
    (edge : Nat) (i : Nat) (s : Slot R) : List V :=
  if s.start < edge then [] else
    match path[i]? with
    | none => []
    | some n => (List.range (a.role n.form).bytesOut).map (l.data i x)

def leak (b : Cut C R) (a : Alphabet C V) (path : Path C)
    (l : Ledger K J V) (y : K → V) (grace : Nat) (i : Nat) (s : Slot R) : List J :=
  if s.start < grace then [] else b.escapes a path l y i s

variable [DecidableEq R] {b : Cut C R} {plan : Plan R}
    (h : b.Transmits a m) (run : m.Run path plan b.deadline) (law : Local a path x l)
    {edge grace : Nat}
    (freezes : ∀ f, edge + b.transit f + 1 ≤ b.deadline)
    (grants : ∀ f, grace + b.tail f ≤ b.deadline)

include h run law freezes in
theorem frozen {i : Nat} {n : Node C} {s : Slot R}
    (get : path[i]? = some n) (found : plan[i]? = some s) (old : s.start < edge)
    {y : K → V} (same : ∀ k ∈ collect plan (b.observed a path l), x k = y k) (d : J) :
    offer a l y d (n,i) = offer a l x d (n,i) := by
  cases kind : a.role n.form <;> try simp [offer,kind]
  rename_i w
  have agreed : Agree l.signal x y n.refs := by
    intro j mem
    obtain ⟨f,t,pick,slot,lag⟩ := (run.valid get found).2.2.2 j mem
    have ok : b.early f.form t := by have := freezes f.form; unfold early; omega
    exact stable h run law same pick slot (usable h ok) ok
  rw [law.address get kind _ agreed]
  cases target : l.select i y d with
  | none => rfl
  | some lane =>
    by_cases good : lane < w
    · have eq : l.data i y lane = l.data i x lane := by
        rcases law.lane get kind lane good with fixed | ⟨j,used,b,wire⟩
        · exact fixed y
        rw [wire,wire,agreed j used]
      simp [guard,good,eq]
    simp [guard,good]
    rfl

include h run law grants in
theorem moving {i : Nat} {n : Node C} {s : Slot R}
    (get : path[i]? = some n) (found : plan[i]? = some s) (late : ¬s.start < edge)
    {y : K → V} (same : ∀ k ∈ collect plan (b.observed a path l), x k = y k)
    {d : J} {v : V} (hit : offer a l y d (n,i) = some v) :
    d ∈ collect plan (b.leak a path l y grace) ∨
      v ∈ collect plan (stock a path l x edge) ∨ Literal a y v := by
  cases kind : a.role n.form <;> simp [offer,kind] at hit
  rename_i w
  cases target : l.select i y d with
  | none => simp [target] at hit
  | some lane =>
    by_cases good : lane < w
    · have eq : l.data i y lane = v := by simpa [guard,target,good] using hit
      subst v
      by_cases escape : b.exception n.form = true ∧ ¬s.start < grace
      · left
        apply mem_collect found
        simpa [leak,escape.2,escapes,get,kind,escape.1] using (law.width get kind y).2 d lane target
      have live : b.exception n.form = false ∨ ∀ f, s.start + b.tail f < b.deadline := by
        by_cases ex : b.exception n.form = true
        · have lt : s.start < grace := Classical.byContradiction (fun no => escape ⟨ex,no⟩)
          exact Or.inr fun f => by have := grants f; omega
        exact Or.inl (Bool.eq_false_iff.mpr ex)
      right
      rcases payload h run law same get found kind good live with old | copy
      · left
        rw [old]
        apply mem_collect found
        simp only [stock,if_neg late,get,kind,Role.bytesOut]
        exact List.mem_map.mpr ⟨lane,List.mem_range.mpr good,rfl⟩
      exact .inr copy
    simp [guard,target,good] at hit
    contradiction

include h run law freezes grants in
theorem residue {answer : (K → V) → J → V} {colors exceptions : Nat}
    (prepared : (collect plan (stock a path l x edge)).length ≤ colors)
    (short : ∀ y, (collect plan (b.leak a path l y grace)).length ≤ exceptions)
    (correct : ∀ y, SameChoices a path l x y → answer y = result a path l y) :
    Residue a answer x (collect plan (b.observed a path l)) (colors+1) exceptions := by
  let allowed := fun y : K → V => ∀ k ∈ collect plan (b.observed a path l), x k = y k
  let rare := fun j y v => j ∈ collect plan (b.leak a path l y grace) ∨
      v ∈ collect plan (stock a path l x edge) ∨ Literal a y v
  have one (j : J) : ∃ old, ∀ y, allowed y → result a path l y j = old ∨ rare j y (result a path l y j) := by
    apply fallback path.zipIdx.reverse (fun y => offer a l y j)
    rintro ⟨op,i⟩ mem
    have get : path[i]? = some op := List.mem_zipIdx_iff_getElem?.mp (List.mem_reverse.mp mem)
    obtain ⟨s,slot⟩ := run.scheduled get
    by_cases before : s.start < edge
    · exact .inl ⟨_,fun _ same => frozen h run law freezes get slot before same j⟩
    exact .inr (fun _ same _ hit => moving h run law grants get slot before same hit)
  let old := fun j => Classical.choose (one j)
  refine ⟨fun j => old j :: collect plan (stock a path l x edge),
    fun _ => Nat.succ_le_succ prepared,?_⟩
  intro y same
  refine ⟨_,short y,fun j => ?_⟩
  rw [correct y (controls h run law same)]
  rcases Classical.choose_spec (one j) y same with eq | exception | paid | raw
  · exact .inr (.inl (List.mem_cons.mpr (.inl eq)))
  · exact .inl exception
  · exact .inr (.inl (List.mem_cons_of_mem _ paid))
  exact .inr (.inr raw)

end Cut
end Accelerando.Palette
