import Accelerando.Core.Capacity

namespace Accelerando.FanIn

/- A block records a connected component of intermediate results. Merging
   makes *every* dependency of the component available to any later user.
   There is no tree assumption: outputs can tap the same block. -/
inductive Pool {Group : Type} (arity : Nat) : Nat → List (List Group) → Prop
  | empty : Pool arity 0 []
  | source {n bs} (g : Group) : Pool arity n bs → Pool arity n ([g] :: bs)
  | permute {n bs cs} : Pool arity n bs → bs.Perm cs → Pool arity n cs
  | join {n bs tail} : Pool arity n (bs ++ tail) → bs.length ≤ arity →
      Pool arity (n + 1) (bs.flatten :: tail)

/-- A potential packs without loss across different output labels.
    One event can increase it by at most one. -/
structure Potential (arity : Nat) where
  value : Nat → Nat
  free : value 1 = 0
  pack : ∀ x y, value x + value y ≤ value (x + y)
  gain : ∀ sizes : List Nat, sizes.length ≤ arity →
    value sizes.sum ≤ demand value sizes + 1

variable {Group : Type} {arity gates : Nat} {blocks : List (List Group)}

private theorem mass {f : Nat → Nat} {k : Nat} (slot : ∀ n, n ≤ k * f n + 1)
    (ns : List Nat) : ns.sum ≤ k * demand f ns + ns.length := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    have := slot n
    simp only [demand, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add] at *
    omega

def binary : Potential 2 where
  value n := n - 1
  free := rfl
  pack := by intros; omega
  gain ns fits := by
    have := mass (k := 1) (f := fun n => n - 1) (by intro n; omega) ns
    omega

def ternary : Potential 3 where
  value n := n / 2
  free := rfl
  pack := by intros; omega
  gain ns fits := by
    have := mass (k := 2) (f := fun n => n / 2) (by intro n; omega) ns
    omega

private theorem add {X : Type} (f g : X → Nat) (xs : List X) :
    demand (fun x => f x + g x) xs = demand f xs + demand g xs := by
  induction xs with
  | nil => simp [demand]
  | cons _ _ ih =>
    simp only [demand, List.map_cons, List.sum_cons] at *
    omega

private theorem swap {X Y : Type} (f : X → Y → Nat) (xs : List X) (ys : List Y) :
    demand (fun x => demand (f x) ys) xs =
      demand (fun y => demand (fun x => f x y) xs) ys := by
  induction xs with
  | nil => simp [demand, List.map_const']
  | cons x xs ih =>
    change demand (f x) ys + demand (fun a => demand (f a) ys) xs =
      demand (fun y => f x y + demand (fun a => f a y) xs) ys
    rw [add, ih]

private theorem mono {X : Type} {xs : List X} {f g : X → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : demand f xs ≤ demand g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem Pool.bound (built : Pool arity gates blocks) (p : Potential arity) :
    demand (fun block => p.value block.length) blocks ≤ gates := by
  induction built with
  | empty => exact Nat.le_refl _
  | source _ _ ih => simpa [demand, p.free] using ih
  | permute _ perm ih =>
    unfold demand at *
    rw [List.sum_eq_foldr, ← (perm.map _).foldr_eq' (by intros; omega), ← List.sum_eq_foldr]
    exact ih
  | @join n bs tail _ fits ih =>
    have h := p.gain (bs.map List.length) (by simpa)
    simp only [demand, List.map_cons, List.sum_cons, List.length_flatten,
      List.map_map, Function.comp_def, List.map_append, List.sum_append] at *
    omega

variable [DecidableEq Group]

/-- Coverage is by connected component, not by a disjoint expression
    tree per output. The same block may cover many groups. -/
def Feasible (arity : Nat) (groups : List Group) (need : Group → Nat) (budget : Nat) :=
  ∃ gates blocks, Pool arity gates blocks ∧ gates ≤ budget ∧
    ∀ g ∈ groups, ∃ b ∈ blocks, need g ≤ b.count g

private theorem Potential.mono (p : Potential arity) {x y : Nat} (h : x ≤ y) :
    p.value x ≤ p.value y := by
  have le := p.pack x (y - x)
  rw [Nat.add_sub_of_le h] at le
  omega

private theorem packEach (p : Potential arity) (ns : List Nat) :
    demand p.value ns ≤ p.value ns.sum := by
  induction ns with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    exact Nat.le_trans (Nat.add_le_add_left ih (p.value x)) (p.pack _ _)

private theorem countMass (g : Group) (xs : List Group) :
    demand (fun x => if x = g then 1 else 0) xs = xs.count g := by
  induction xs with
  | nil => simp [demand]
  | cons x xs ih =>
    rw [List.count_cons]
    simp only [demand, List.map_cons, List.sum_cons, beq_iff_eq] at *
    rw [ih, Nat.add_comm]

private theorem labels (p : Potential arity) {groups : List Group} (distinct : groups.Nodup)
    (block : List Group) :
    demand (fun g => p.value (block.count g)) groups ≤ p.value block.length := by
  have counts : demand (fun g => block.count g) groups ≤ block.length := by
    have h := swap (fun g x => if x = g then 1 else 0) groups block
    simp only [countMass] at h
    rw [h]
    have ones : demand (fun _ => 1) block = block.length := by simp [demand, List.map_const']
    refine Nat.le_trans (mono fun x _ => ?_) (Nat.le_of_eq ones)
    rw [show (fun g => if x = g then 1 else 0) = (fun g => if g = x then 1 else 0) from
      funext fun g => by simp only [eq_comm (a := x) (b := g)], countMass]
    exact List.nodup_iff_count.mp distinct x
  have le := packEach p (groups.map fun g => block.count g)
  simp only [demand, List.map_map, Function.comp_def] at *
  exact Nat.le_trans le (p.mono counts)

private theorem member {X : Type} {x : X} {xs : List X} (f : X → Nat)
    (h : x ∈ xs) : f x ≤ demand f xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | mem
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih mem) (Nat.le_add_left _ _)

/-- Credit assigned to a label cannot be spent again by another output. -/
theorem Feasible.bound {groups : List Group} {need : Group → Nat} {budget : Nat}
    (plan : Feasible arity groups need budget) (distinct : groups.Nodup)
    (p : Potential arity) : demand (fun g => p.value (need g)) groups ≤ budget := by
  obtain ⟨_, bs, built, paid, ready⟩ := plan
  let f := fun (g : Group) (b : List Group) => p.value (b.count g)
  have le : demand (fun g => p.value (need g)) groups ≤
      demand (fun g => demand (f g) bs) groups := by
    apply mono
    intro g hg
    obtain ⟨b, mem, count⟩ := ready g hg
    exact Nat.le_trans (p.mono count) (member (f g) mem)
  rw [swap] at le
  have inner := Nat.le_trans (mono (xs := bs) fun b _ => labels p distinct b) (built.bound p)
  exact Nat.le_trans le (Nat.le_trans inner paid)

/-- A construction for one group extends to an optimal joint plan. -/
def Attains (p : Potential arity) (Group : Type) [DecidableEq Group] :=
  ∀ (g : Group) (n : Nat) {k bs}, Pool arity k bs →
    ∃ b, Pool arity (k + p.value n) (b :: bs) ∧ n ≤ b.count g

theorem Attains.iff {p : Potential arity} (make : Attains p Group)
    {groups : List Group} {need : Group → Nat} {budget : Nat} (distinct : groups.Nodup) :
    Feasible arity groups need budget ↔ demand (fun g => p.value (need g)) groups ≤ budget := by
  refine ⟨fun plan => plan.bound distinct p, fun fits => ?_⟩
  have supply (gs : List Group) :
      ∃ bs, Pool arity (demand (fun g => p.value (need g)) gs) bs ∧
        ∀ g ∈ gs, ∃ b ∈ bs, need g ≤ b.count g := by
    induction gs with
    | nil => exact ⟨[], .empty, by simp⟩
    | cons g gs ih =>
      obtain ⟨bs, built, ready⟩ := ih
      obtain ⟨b, paid, count⟩ := make g (need g) built
      refine ⟨b :: bs, ?_, ?_⟩
      · simpa only [demand, List.map_cons, List.sum_cons, Nat.add_comm] using paid
      · intro h mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact ⟨b, List.mem_cons_self, count⟩
        · obtain ⟨c, member, enough⟩ := ready h later
          exact ⟨c, List.mem_cons_of_mem _ member, enough⟩
  obtain ⟨bs, built, ready⟩ := supply groups
  exact ⟨_, bs, built, fits, ready⟩

theorem binary_attains : Attains binary Group := by
  intro g n k bs built
  induction n with
  | zero => exact ⟨[g], .source g built, Nat.zero_le _⟩
  | succ n ih =>
    cases n with
    | zero => exact ⟨[g], .source g built, by simp⟩
    | succ n =>
      obtain ⟨b, paid, enough⟩ := ih
      refine ⟨g :: b, ?_, by simpa using Nat.succ_le_succ enough⟩
      rw [show k + binary.value (n + 1 + 1) = k + binary.value (n + 1) + 1 from by
        simp only [binary]; omega]
      simpa using Pool.join (bs := [[g], b]) (.source g paid) (by simp)

theorem ternary_attains : Attains ternary Group := by
  intro g n k bs built
  induction n using Nat.strongRecOn with
  | ind n ih => match n with
  | 0 => exact ⟨[g], .source g built, Nat.zero_le _⟩
  | 1 => exact ⟨[g], .source g built, by simp⟩
  | n + 2 =>
    obtain ⟨b, paid, enough⟩ := ih n (by omega)
    refine ⟨g :: g :: b, ?_, by simp; omega⟩
    rw [show k + ternary.value (n + 2) = k + ternary.value n + 1 from by
      simp only [ternary]; omega]
    simpa using Pool.join (bs := [[g], [g], b]) (.source g (.source g paid)) (by simp)

theorem binary_iff {groups : List Group} {need : Group → Nat} {budget : Nat}
    (distinct : groups.Nodup) :
    Feasible 2 groups need budget ↔ demand (fun g => need g - 1) groups ≤ budget :=
  binary_attains.iff distinct

theorem ternary_iff {groups : List Group} {need : Group → Nat} {budget : Nat}
    (distinct : groups.Nodup) :
    Feasible 3 groups need budget ↔ demand (fun g => need g / 2) groups ≤ budget :=
  ternary_attains.iff distinct

end Accelerando.FanIn
