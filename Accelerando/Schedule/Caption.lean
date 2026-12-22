import Accelerando.Schedule.Leash
import Accelerando.Schedule.Retirement
import Accelerando.Schedule.Probe

namespace Accelerando.Joint.Scoreboard

variable {I K G R : Type}

private def value (xs : List I) (f : I → Nat) (i : Nat) :=
  (xs[i]?.map f).getD 0

private theorem atIndex {xs : List I} {i : Nat} {x : I} (f : I → Nat) (eq : xs[i]? = some x) :
    value xs f i = f x := by simp [value,eq]

private theorem sorted {xs : List I} {f : I → Nat}
    (h : xs.Pairwise (fun a b => f a ≤ f b)) (i j : Nat) (le : i ≤ j) (hj : j < xs.length) :
    value xs f i ≤ value xs f j := by
  rw [atIndex _ (List.getElem?_eq_getElem (show i < xs.length by omega)),
    atIndex _ (List.getElem?_eq_getElem hj)]
  rcases Nat.eq_or_lt_of_le le with rfl|lt
  · exact Nat.le_refl _
  exact List.pairwise_iff_getElem.mp h _ _ _ _ lt

private theorem indexSum (xs : List I) (f : I → Nat) :
    demand (value xs f) (List.range xs.length) = demand f xs := by
  unfold demand
  congr 1
  apply List.ext_getElem
  · simp
  intro i a b
  rw [List.getElem_map,List.getElem_map,List.getElem_range,
    atIndex _ (List.getElem?_eq_getElem (show i < xs.length by simpa using b))]

private theorem occupancy {z : Tile G R} {c : Cadence} {h t cap : Nat}
    (bounds : live c h t z ≤ cap) (xs : List Nat) (uniq : xs.Nodup)
    (overlap : ∀ i ∈ xs, i < z.length ∧ value z (fun b => c.atTick b.enter) i ≤ t ∧
      t < value z (exits c h) i) : xs.length ≤ cap := by
  rw [live,← indexSum] at bounds
  rw [show xs.length = demand (fun _ => 1) xs by
    simp [demand,List.map_const',List.sum_replicate_nat]]
  refine Nat.le_trans (demand_embed id uniq ?_ (by intros; assumption)) bounds
  intro i hi _
  obtain ⟨lt,arrive,stay⟩ := overlap _ hi
  have e := List.getElem?_eq_getElem lt
  simp only [id,atIndex _ e] at arrive stay ⊢
  exact ⟨List.mem_range.mpr lt,by rw [if_pos ⟨arrive,stay⟩]; exact Nat.le_refl _⟩

/-- The visible record per instruction: it may be the first of
    several renamed jobs, but it is the only one with I/O. -/
structure Caption (K : Type) where
  tag : Probe K
  duration : Nat

namespace Caption

def stamp (c : Cadence) (p : Probe K) (b : Beat G R) := (p,c.atTick b.issue)

def log (c : Cadence) (ps : List (Probe K)) (z : Tile G R) :=
  (List.zipWith (stamp c) ps z).filter fun x => x.1.active

def asks (code : I → Caption K) (e : I) (j : K) := (code e).tag = .request j
def uses (code : I → Caption K) (e : I) (j : K) (δ : Nat) :=
  ∃ lines, (code e).tag = .demand lines ∧ j ∈ lines ∧ δ = (code e).duration

variable {xs : List I} {code : I → Caption K} {z : Tile G R}
  {c : Cadence} {age cap transit d : Nat} {send : K → Nat} {need : K → Prop}

structure Account (xs : List I) (code : I → Caption K) (z : Tile G R)
    (c : Cadence) (age cap : Nat) : Prop where
  cost : xs.map (duration ∘ code) = z.map (fun b => b.op.execute.duration)
  leave : z.Pairwise fun x y => exits c age x ≤ exits c age y
  slots : ∀ t, live c age t z ≤ cap
  pays : ∀ b ∈ z, b.enter ≤ b.issue ∧ c.atTick b.issue + b.op.execute.duration ≤ exits c age b

theorem Account.project (a : Account xs code z c age cap)
    (done : ∀ k, need k → send k + transit ≤ d)
    (permit : ∀ k, need k → ∃ t, (.request k,t) ∈ log c (xs.map (tag ∘ code)) z ∧ t < send k)
    (wait : ∀ ls t, (.demand ls,t) ∈ log c (xs.map (tag ∘ code)) z →
      ∀ k ∈ ls, send k + transit ≤ t) :
    Nonempty (Leash xs need (asks code) (uses code) cap transit d) := by
  have length : z.length = xs.length := by simpa using congrArg List.length a.cost.symm
  let rob : Reorder xs.length cap := {
    rename := value z (fun b => c.atTick b.enter)
    retire := value z (exits c age)
    enter := fun i j le hj => sorted (a.leave.imp (by
      intro x y h
      exact c.order.mpr (Nat.le_of_add_le_add_right (c.order.mp h)))) i j le (by omega)
    leave := fun i j le hj => sorted a.leave i j le (by omega)
    fits := fun t l u f => occupancy (a.slots t) l u (fun i hi => ⟨by rw [length]; exact (f i hi).1,(f i hi).2⟩)
  }
  refine ⟨rob,send,done,?_,?_⟩
  · intro k hk
    obtain ⟨t,mem,lt⟩ := permit k hk
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp (List.mem_filter.mp mem).1
    rw [List.getElem?_zipWith,List.getElem?_map] at hit
    cases he : xs[i]? with
    | none => simp [he] at hit
    | some e =>
      cases hb : z[i]? with
      | none => simp [hb] at hit
      | some b =>
        simp [he,hb,stamp] at hit
        refine ⟨i,e,he,hit.1,?_⟩
        change value z _ i < _
        rw [atIndex _ hb]
        rw [← hit.2] at lt
        exact Nat.lt_of_le_of_lt (c.order.mpr (a.pays b (List.mem_of_getElem? hb)).1) lt
  intro i e atI k δ used
  obtain ⟨ls,tagged,inside,rfl⟩ := used
  have ok := (List.getElem?_eq_some_iff.mp atI).choose
  let b := z[i]'(by omega)
  have hb : z[i]? = some b := List.getElem?_eq_getElem (by omega)
  have cost := congrArg (fun l => l[i]?) a.cost
  simp only [List.getElem?_map,atI,hb,Function.comp_apply,Option.map_some,Option.some.injEq] at cost
  have member : (.demand ls,c.atTick b.issue) ∈ log c (xs.map (tag ∘ code)) z := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_iff_getElem?.mpr ⟨i,?_⟩,rfl⟩
    simp [List.getElem?_zipWith,hb,atI,tagged,stamp]
  change _ ≤ value z _ i
  rw [atIndex _ hb,cost]
  exact Nat.le_trans (Nat.add_le_add_right (wait _ _ member _ inside) _)
    (a.pays b (List.mem_of_getElem? hb)).2

end Caption
end Accelerando.Joint.Scoreboard
