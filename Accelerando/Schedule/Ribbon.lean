import Accelerando.Schedule.Loom

namespace Accelerando.Joint

theorem demand_perm {I : Type} {xs ys : List I} (v : I → Nat) (p : xs.Perm ys) :
    demand v xs = demand v ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [demand] at ih ⊢; exact ih
  | swap => simp [demand]; omega
  | trans _ _ a b => exact a.trans b

/-- Pack dispatch in program order with one ticket width per event.
    A route can charge several resources with different capacities. -/
structure Ribbon (I R : Type) where
  pitch : Nat
  width : I → Nat
  route : I → Route R

namespace Ribbon
variable {I R : Type} [DecidableEq I] (b : Ribbon I R) {xs : List I}

/-- The first position of the ticket, before quantization. -/
def rank (x : I) : List I → Nat
  | [] => 0
  | y :: ys => if x = y then 0 else b.width y + rank x ys

def tick (xs : List I) (x : I) := b.rank x xs / b.pitch

def loom (xs : List I) : Loom I R :=
  ⟨xs,fun x => ⟨b.tick xs x,b.route x⟩⟩

theorem within {x : I} (h : x ∈ xs) : b.rank x xs + b.width x ≤ demand b.width xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [rank]
    change _ ≤ b.width y + demand b.width ys
    split
    · subst x; omega
    next ne =>
      have := ih ((List.mem_cons.mp h).resolve_left ne)
      omega

private theorem in_order (h : xs.Nodup) :
    xs.Pairwise fun x y => b.rank x xs ≤ b.rank y xs := by
  induction xs with
  | nil => exact .nil
  | cons x ys ih =>
    rw [List.nodup_cons] at h
    rw [List.pairwise_cons]
    refine ⟨fun _ _ => by simp [rank],?_⟩
    apply (ih h.2).imp_of_mem
    intro a c ha hc le
    have p : a ≠ x := fun eq => h.1 (eq ▸ ha)
    have q : c ≠ x := fun eq => h.1 (eq ▸ hc)
    simp [rank,p,q,le]

theorem order (h : xs.Nodup) :
    xs.Pairwise fun x y => b.tick xs x ≤ b.tick xs y :=
  (b.in_order h).imp fun le => Nat.div_le_div_right le

theorem separate {x y : I} (a : x ∈ xs) (c : y ∈ xs) (ne : x ≠ y) :
    b.rank x xs + b.width x ≤ b.rank y xs ∨ b.rank y xs + b.width y ≤ b.rank x xs := by
  induction xs with
  | nil => contradiction
  | cons i is ih =>
    rw [rank,rank]
    by_cases u : x = i
    · subst i; simp [Ne.symm ne]
    by_cases v : y = i
    · subst i; simp [ne]
    have := ih ((List.mem_cons.mp a).resolve_left u) ((List.mem_cons.mp c).resolve_left v)
    rw [if_neg u,if_neg v]; omega

variable [DecidableEq R]

/-- Minimum separation, in positions, for any two users of one unit.
    A zero spacing excludes that unit altogether. -/
structure Budget (b : Ribbon I R) (rate gap : R → Nat) : Prop where
  pitch : 0 < b.pitch
  capacity : ∀ r, gap r > 0 → b.pitch ≤ rate r * gap r
  localUse : ∀ x r t, load ((⟨0,b.route x⟩ : Slot R).draws .single) r t ≤
    if 0 < gap r ∧ gap r ≤ b.width x ∧ t = 0 then 1 else 0

omit [DecidableEq I] [DecidableEq R] in
private theorem far {u v span : Nat} (sep : u + span ≤ v) (same : u / b.pitch = v / b.pitch)
    (gap : 0 < span) : u % b.pitch / span < v % b.pitch / span := by
  have low := Nat.mod_add_div u b.pitch
  have high := Nat.mod_add_div v b.pitch
  rw [same] at low
  have le : u % b.pitch + span ≤ v % b.pitch := by omega
  have step : (u % b.pitch + span)/span ≤ v % b.pitch/span := Nat.div_le_div_right le
  rw [Nat.add_div_right _ gap] at step
  exact step

theorem pack {rate gap : R → Nat} (h : b.Budget rate gap) (unique : xs.Nodup) :
    Fits (fun r _ => rate r) (footprint .single (b.loom xs).plan) := by
  intro r t
  rw [Loom.fare]
  let f := fun i => load (((b.loom xs).slot i).draws .single) r t
  let pos := fun i => b.rank i xs % b.pitch / gap r
  have facts (i) (paid : 0 < f i) :
      b.rank i xs / b.pitch = t ∧ 0 < gap r ∧ gap r ≤ b.width i ∧ f i ≤ 1 := by
    have bill := h.localUse i r (t-b.tick xs i)
    by_cases le : b.tick xs i ≤ t
    · have same : f i = load ((⟨0,b.route i⟩ : Slot R).draws .single) r (t-b.tick xs i) := by
        simp only [f,loom,load,Slot.draws,demand,List.map_map,Function.comp_def,
          Workload.phase,Nat.zero_add]
        congr 2
        funext u
        simp [show b.tick xs i + u.tick = t ↔ u.tick = t - b.tick xs i by omega]
      rw [← same] at bill
      unfold tick at le bill
      split at bill
      · next ok => exact ⟨by omega,ok.1,ok.2.1,bill⟩
      omega
    have empty : f i = 0 := by
      simp only [f,loom,load,Slot.draws,demand,List.map_map,Function.comp_def,Workload.phase]
      have none (s : Draw R) : b.tick xs i + s.tick ≠ t := by omega
      simp [none,List.map_const']
    omega
  have count : rate r = demand (fun _ => 1) (List.range (rate r)) := by
    simp [demand,List.map_const']
  refine Nat.le_trans ?_ (Nat.le_of_eq count.symm)
  change demand f xs ≤ _
  apply demand_embed pos unique
  · intro i _ paid
    obtain ⟨_,g,_,one⟩ := facts i paid
    exact ⟨List.mem_range.mpr ((Nat.div_lt_iff_lt_mul g).mpr
      (Nat.lt_of_lt_of_le (Nat.mod_lt _ h.pitch) (h.capacity _ g))),one⟩
  intro i hi a j hj c eq
  obtain ⟨s,g,l,_⟩ := facts i a
  obtain ⟨u,_,m,_⟩ := facts j c
  apply Decidable.byContradiction
  intro ne
  rcases b.separate hi hj ne with left | right
  · exact Nat.ne_of_lt (b.far (by omega : b.rank i xs + gap r ≤ b.rank j xs)
      (s.trans u.symm) g) eq
  exact Nat.ne_of_lt (b.far (by omega : b.rank j xs + gap r ≤ b.rank i xs)
    (u.trans s.symm) g) eq.symm

end Ribbon
end Accelerando.Joint
