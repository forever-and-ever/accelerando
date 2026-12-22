import Accelerando.Core.Multiplicity
import Accelerando.Bounds.Bands
import Accelerando.Core.Inventory
import Accelerando.Core.Valuation

namespace Accelerando.Inventory

structure Order (K V : Type) where
  keys : List K
  target : K → V
  full : V → V → Prop
  labels : List V
  places : keys.Nodup
  unique : labels.Nodup
  total : ∀ k ∈ keys, target k ∈ labels

structure State (K V : Type) where
  data : K → V
  stock : V → Prop

namespace Order
variable {K V : Type} [DecidableEq K] [DecidableEq V]
  (q : Order K V) (x : State K V) {z : K → V} {i : Inventory K V}

def accepts (z : K → V) := ∀ k ∈ q.keys, z k = q.target k
def wrong := q.keys.filter fun k => x.data k != q.target k

open Classical in
noncomputable def claims := (q.wrong x).filter fun k =>
  decide (q.full (x.data k) (q.target k) ∧ ¬x.stock (q.target k))

noncomputable def n (v : V) := ((q.claims x).map q.target).count v
noncomputable def debt (h : Nat) := (q.wrong x).length + Bands.area (q.n x) q.labels h

/-- The extra touches due after buying these labels. -/
noncomputable def extra (paid : List V) := (q.claims x).filter fun k =>
  decide (q.target k ∉ paid)

omit [DecidableEq K] in
theorem extra_bill (paid : List V) :
    (q.extra x paid).length = Bands.due (q.n x) q.labels paid := by
  let f (k : K) (v : V) := if v ∉ paid ∧ q.target k = v then 1 else 0
  have column (v : V) : (if v ∈ paid then 0 else q.n x v) = demand (fun k => f k v) (q.claims x) := by
    unfold n
    induction q.claims x with
    | nil => simp [demand]
    | cons k ks ih =>
      rw [List.map_cons,List.count_cons]
      by_cases p : v ∈ paid <;> by_cases e : q.target k = v <;>
        simp [f,demand,p,e] at ih ⊢ <;> omega
  have row (k) (mem : k ∈ q.claims x) :
      demand (f k) q.labels = if q.target k ∈ paid then 0 else 1 := by
    have atKey := q.total k (List.mem_filter.mp (List.mem_filter.mp mem).1).1
    have hits := q.unique.count (a:=q.target k)
    rw [if_pos atKey] at hits
    have sum (vs : List V) : demand (f k) vs =
        if q.target k ∈ paid then 0 else vs.count (q.target k) := by
      induction vs with
      | nil => simp [demand]
      | cons v vs ih =>
        rw [List.count_cons]
        by_cases eq : v = q.target k
        · subst v; by_cases p : q.target k ∈ paid <;> simp [f,p,demand] at ih ⊢ <;> omega
        simp [f,Ne.symm eq,eq,demand] at ih ⊢
        exact ih
    rw [sum,hits]
  rw [Bands.due]
  have replace : (fun v => if v ∈ paid then 0 else q.n x v) =
      (fun v => demand (fun k => f k v) (q.claims x)) := funext column
  rw [replace,demand_swap]
  unfold extra
  have add (xs : List K) (sub : xs ⊆ q.claims x) :
      (xs.filter fun k => decide (q.target k ∉ paid)).length =
        demand (fun k => demand (f k) q.labels) xs := by
    induction xs with
    | nil => rfl
    | cons k xs ih =>
      obtain ⟨mem,tail⟩ := List.cons_subset.mp sub
      change _ = demand (f k) q.labels + demand (fun k => demand (f k) q.labels) xs
      rw [row k mem,← ih tail,List.filter_cons]
      by_cases p : q.target k ∈ paid <;> simp [p,Nat.add_comm]
  exact add _ (fun _ a => a)

omit [DecidableEq K] in
private theorem needed (k) :
    k ∈ q.wrong x ↔ k ∈ q.keys ∧ x.data k ≠ q.target k := by simp [wrong]

private theorem incurred (ok : q.accepts z) (inv : i.Covers x.stock q.full x.data z) :
    (q.wrong x).length + (q.extra x i.mints).length ≤ i.touches.length := by
  classical
  rw [← List.length_append]
  apply multiplicity
  intro k
  have w : (q.wrong x).Nodup := q.places.sublist List.filter_sublist
  have e : (q.extra x i.mints).Nodup := (w.sublist List.filter_sublist).sublist List.filter_sublist
  rw [List.count_append,w.count,e.count]
  by_cases mem : k ∈ q.wrong x
  · have bad := (q.needed x k).mp mem
    have same := ok k bad.1
    have once : 0 < i.touches.count k := List.count_pos_iff.mpr (by
      apply Classical.byContradiction; intro miss; exact bad.2 ((inv.frame k miss).trans same))
    rw [if_pos mem]
    split
    · next more =>
      obtain ⟨claim,p⟩ := List.mem_filter.mp more
      obtain ⟨full,novel⟩ := of_decide_eq_true (List.mem_filter.mp claim).2
      have single : i.touches.count k ≠ 1 := by
        intro one
        have := inv.single k one (same.symm ▸ full)
        rw [same] at this
        exact of_decide_eq_true p (this.resolve_left novel)
      omega
    omega
  have none : k ∉ q.extra x i.mints :=
    fun f => mem (List.mem_filter.mp (List.mem_filter.mp f).1).1
  rw [if_neg mem,if_neg none]
  exact Nat.zero_le _

theorem lower (ok : q.accepts z) (inv : i.Covers x.stock q.full x.data z) (h : Nat) :
    q.debt x h ≤ i.touches.length + i.mints.length*h := by
  have w := q.incurred x ok inv
  rw [q.extra_bill x] at w
  have p := Bands.price (q.n x) _ q.unique i.mints h
  unfold debt; omega

theorem finish (paid : List V) :
    ∃ z, q.accepts z ∧ (Inventory.mk (q.wrong x ++ q.extra x paid) paid).Covers
      x.stock q.full x.data z := by
  classical
  let z k := if k ∈ q.keys then q.target k else x.data k
  refine ⟨z,fun k hk => if_pos hk,?_,?_⟩
  · intro k miss
    have none : k ∉ q.wrong x := fun h => miss (List.mem_append_left _ h)
    rw [needed] at none
    unfold z
    split <;> simp_all
  intro k one full
  change (q.wrong x ++ q.extra x paid).count k = 1 at one
  have mem : k ∈ q.wrong x := by
    have touched := List.count_pos_iff.mp (Nat.lt_of_lt_of_eq (by decide : 0 < 1) one.symm)
    exact (List.mem_append.mp touched).elim id fun f =>
      (List.mem_filter.mp (List.mem_filter.mp f).1).1
  have eq : z k = q.target k := if_pos ((q.needed x k).mp mem).1
  rw [eq] at full ⊢
  apply Classical.byContradiction
  intro neither
  have extra : k ∈ q.extra x paid :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem,
      decide_eq_true ⟨full,fun h => neither (.inl h)⟩⟩,
      decide_eq_true (fun h => neither (.inr h))⟩
  rw [List.count_append] at one
  have := List.count_pos_iff.mpr mem
  have := List.count_pos_iff.mpr extra
  omega

def Feasible (W M : Nat) :=
  ∃ z i, q.accepts z ∧ Inventory.Covers i x.stock q.full x.data z ∧
    i.touches.length ≤ W ∧ i.mints.length ≤ M

theorem frontier {W M : Nat} : q.Feasible x W M ↔ ∀ h, q.debt x h ≤ W + M*h := by
  constructor
  · rintro ⟨_,_,ok,inv,w,m⟩ h
    exact Nat.le_trans (q.lower x ok inv h) (Nat.add_le_add w (Nat.mul_le_mul_right h m))
  intro law
  have base := law 0
  unfold debt at base law
  rw [Nat.mul_zero] at base
  obtain ⟨paid,small,due⟩ := Bands.cover (q.n x) q.labels (M:=M) (E:=W-(q.wrong x).length)
    fun h => by have := law h; omega
  obtain ⟨z,ok,real⟩ := q.finish x paid
  refine ⟨z,_,ok,real,?_,small⟩
  change (q.wrong x ++ q.extra x paid).length ≤ W
  rw [List.length_append,q.extra_bill x]
  omega

theorem tight (h : Nat) :
    ∃ z i, q.accepts z ∧ Inventory.Covers i x.stock q.full x.data z ∧
      i.touches.length + i.mints.length*h = q.debt x h := by
  let paid := Bands.buy (q.n x) q.labels h
  obtain ⟨z,ok,real⟩ := q.finish x paid
  refine ⟨_,_,ok,real,?_⟩
  change (q.wrong x ++ q.extra x paid).length + paid.length*h = _
  rw [List.length_append,q.extra_bill x,Nat.add_assoc,debt,Bands.matchPrice]

/-- Read backward: the reserve at the start of a segment must be
    covered by the segment and the residual reserve at the end. -/
def rewind (h : Nat) : Move (State K V) := fun y x w c =>
  w = 0 ∧ ∃ i, Inventory.Covers i x.stock q.full x.data y.data ∧
    (∀ v, y.stock v → x.stock v ∨ v ∈ i.mints) ∧
    c = i.touches.length + i.mints.length*h

theorem drift (h : Nat) : Move.Funds (q.rewind h) (fun s => q.debt s h) := by
  rintro y s _ _ ⟨rfl,i,first,kept,rfl⟩
  obtain ⟨z,j,ok,last,bill⟩ := q.tight y h
  have paid : j.Covers (fun v => s.stock v ∨ v ∈ i.mints) q.full y.data z :=
    ⟨last.frame,fun k e a => (last.single k e a).imp_left (kept _)⟩
  have := q.lower s ok (first.join paid) h
  simp only [Inventory.join,List.length_append,Nat.add_mul] at this
  simp only [Nat.zero_add]
  omega

/-- No valuation vanishing at a finished state can charge more.
    Even with access to all the data and all the stock. -/
theorem maximal (h : Nat) {φ : State K V → Nat} (valid : Move.Funds (q.rewind h) φ)
    (done : ∀ s, q.accepts s.data → φ s = 0) : φ x ≤ q.debt x h := by
  obtain ⟨z,i,ok,run,fee⟩ := q.tight x h
  let y : State K V := ⟨z,x.stock⟩
  have step : q.rewind h y x 0 (q.debt x h) :=
    ⟨rfl,i,run,fun _ => Or.inl,fee.symm⟩
  simpa only [Nat.zero_add,done y ok,Nat.add_zero] using valid step

omit [DecidableEq K] in
theorem done (ok : q.accepts x.data) (h : Nat) : q.debt x h = 0 := by
  have none : q.wrong x = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k h
    obtain ⟨m,bad⟩ := (q.needed x k).mp h
    exact bad (ok k m)
  simp [debt,none,Bands.area,demand,n,claims,List.map_const']

end Order
end Accelerando.Inventory
