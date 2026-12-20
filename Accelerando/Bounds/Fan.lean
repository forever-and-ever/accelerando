import Accelerando.Bounds.Redirect

namespace Accelerando.Cone
open Puncture Census
variable {n c a b cut : Nat} {P A V Y : Type}

/-- Per-input account. Nothing requires the same addresses or the same
    cone for different inputs. -/
structure Account (P A : Type) (n c : Nat) where
  roots : Roots P A
  rows : Fin c → P → List (Fin n)

theorem Tree.single {x y : Tree P A} {moved : P → Prop} (h : x.Rift moved y) :
    ∃ p, moved p ∧ x.Rift (· = p) y := by
  induction x generalizing y with
  | fixed => contradiction
  | tap p _ =>
    rcases h with changed | ⟨q,hq,change⟩
    · exact ⟨_,changed,.inl rfl⟩
    exact ⟨_,change,.inr ⟨q,hq,rfl⟩⟩
  | join _ _ _ _ left right =>
    cases y with
    | join _ _ _ _ =>
      rcases h with ⟨ne,p,hp,c⟩ | l | r
      · exact ⟨_,c,.inl ⟨ne,p,hp,rfl⟩⟩
      · obtain ⟨p,c,b⟩ := left l
        exact ⟨_,c,.inr (.inl b)⟩
      obtain ⟨p,c,b⟩ := right r
      exact ⟨_,c,.inr (.inr b)⟩
    | _ => contradiction

theorem Roots.single {x y : Roots P A} {moved : P → Prop} (h : x.Separate moved y) :
    ∃ p, moved p ∧ x.Separate (· = p) y := by
  rcases h with r | ⟨i,a,b,p,q,r⟩
  · obtain ⟨_,c,w⟩ := Tree.single r
    exact ⟨_,c,.inl w⟩
  obtain ⟨_,c,w⟩ := Tree.single r
  exact ⟨_,c,.inr ⟨i,a,b,p,q,w⟩⟩

namespace Account
variable {u v : Account P A n c}

def moved (u : Account P A n c) (x y : Board n c V) (p : P) :=
  ∃ j i, i ∈ u.rows j p ∧ x j i ≠ y j i

def Distinguishes (x y : Board n c V) (u v : Account P A n c) :=
  u.roots.decisions.length = v.roots.decisions.length →
    u.roots.Separate (u.moved x y) v.roots

structure Fits (u : Account P A n c) (cut : Nat) (due : P → Nat) : Prop where
  ready : u.roots.Ready due (cut+3)
  column : ∀ j, ∃ base, Layer due cut (u.rows j) base ∧ base.length+11 < 2*n

private theorem crowd {R : Type} [DecidableEq R] (xs ys : List R)
    (bill : ∀ x, xs.count x ≤ ys.count x) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have mem : x ∈ ys := List.count_pos_iff.mp (Nat.lt_of_lt_of_le
      (by rw [List.count_cons_self]; omega) (bill x))
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp mem
    have less : ∀ i, xs.count i ≤ (l ++ r).count i := by
      intro i
      specialize bill i
      by_cases h : x = i
      · subst i; simp at bill ⊢; omega
      simp [h] at bill ⊢
      exact bill
    simpa [← Nat.add_assoc] using ih _ less

private theorem short {xs : List (Fin n)} (lt : xs.length < 2*n) :
    ∃ i, xs.count i < 2 := by
  apply Classical.byContradiction
  intro no
  have all (i) : 2 ≤ xs.count i := Nat.le_of_not_gt fun h => no ⟨i,h⟩
  have le := crowd (List.finRange n ++ List.finRange n) xs (by
    intro i
    simpa [List.count_append,(List.nodup_finRange n).count] using all i)
  simp at le
  omega

variable [Inhabited A]

theorem hide {due : P → Nat} (cost : u.Fits cut due) (x : Board n c V) :
    ∃ h, ∀ (y : Board n c V) (v : Account P A n c) (due' : P → Nat)
      (other : v.Fits cut due'),
      Roots.notice cost.ready = Roots.notice other.ready →
      Outside h x y → ¬Distinguishes x y u v := by
  have holes (j) : ∃ i, ∀ p, i ∈ u.rows j p →
      ∀ (v : Account P A n c) (due' : P → Nat) (other : v.Fits cut due'),
        Roots.notice cost.ready = Roots.notice other.ready → ¬u.roots.Separate (· = p) v.roots := by
    obtain ⟨base,bill,thin⟩ := cost.column j
    obtain ⟨i,few⟩ := short (Nat.lt_of_le_of_lt (Roots.eleven bill cost.ready) thin)
    refine ⟨i,?_⟩
    intro p hit v due' other same sep
    exact Nat.not_le_of_lt few
      (Roots.pays (moved := (· = p)) bill (fun _ eq => eq.symm ▸ hit) cost.ready other.ready sep same)
  let missing := fun j => Classical.choose (holes j)
  refine ⟨missing,?_⟩
  intro y v due' other same visible diff
  have count := congrArg Fin.val (Prod.mk.inj same).1
  obtain ⟨p,⟨j,i,mem,ne⟩,via⟩ := Roots.single (diff count)
  have eq : i = missing j := Classical.byContradiction (fun adjacent =>
    ne (visible j i adjacent))
  subst i
  exact Classical.choose_spec (holes j) p mem v due' other same via

/-- This bound admits data-dependent paths, schedules, arbitrary
    steering and finite side channels. No fixed wiring assumption. -/
theorem bound {result : Board n c V → Y} (recovers : Recovers result)
    (data : Code V b) (aux : Code A a) (pos : 0 < n) (base : 0 < b)
    (path : Board n c V → Account P A n c)
    (law : ∀ x y, result x ≠ result y → Distinguishes x y (path x) (path y))
    (cheap : ∀ x, ∃ due, (path x).Fits cut due) :
    b^c ≤ (cut+3)*(alphabet a 3 * alphabet a 1)*n^c := by
  let channel := (Code.index (cut+3)).pair ((code aux 3).pair (code aux 1))
  let msg := fun x => Roots.notice (Classical.choose_spec (cheap x)).ready
  refine Puncture.bound data channel recovers pos base msg ?_
  intro x
  obtain ⟨mask,no⟩ := hide (Classical.choose_spec (cheap x)) x
  refine ⟨mask,?_⟩
  intro y same visible
  exact Classical.byContradiction fun ne =>
    no y (path y) _ (Classical.choose_spec (cheap y)) same visible (law x y ne)

end Account
end Accelerando.Cone
