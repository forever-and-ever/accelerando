import Accelerando.Bounds.Majorize
import Accelerando.Bounds.Tariffs
import Accelerando.Models.Afterglow

namespace Accelerando.Afterglow

def weave (xs : List Nat) := xs.flatMap pulse

theorem rows (xs : List Nat) :
    (weave xs).count true = xs.length ∧ (weave xs).count false = demand id xs ∧
    (weave xs).length = xs.length + demand id xs := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih =>
    rw [weave,List.flatMap_cons]
    change (pulse x ++ weave xs).count true = _ ∧
      (pulse x ++ weave xs).count false = x + demand id xs ∧
      (pulse x ++ weave xs).length = _+(x + demand id xs)
    simp [pulse,List.count_replicate,ih]
    omega

theorem terrace (H : Nat) (xs : List Nat) :
    price H (weave xs) = (weave xs).length + Bands.area id xs H := by
  suffices ∀ i, (meter H).cost i (weave xs) =
      (weave xs).length + Bands.area id xs H from this _
  induction xs with
  | nil => intro i;rfl
  | cons x xs ih =>
    intro i
    change (meter H).cost i (pulse x ++ weave xs) =
      (pulse x ++ weave xs).length + (min H x + Bands.area id xs H)
    rw [gap,ih,List.length_append,show (pulse x).length = x+1 by simp [pulse]]
    omega

/-- A linear word may cut one of the rows in two. -/
theorem diagram (w : List Bool) (active : 0 < w.count true) :
    ∃ xs : List Nat, xs.length = w.count true ∧ demand id xs = w.count false ∧
      ∀ H, price H w = w.length + Bands.area id xs H := by
  have pieces (u : List Bool) : ∃ i xs, u = List.replicate i false ++ weave xs := by
    induction u with
    | nil => exact ⟨0,[],rfl⟩
    | cons b u ih =>
      obtain ⟨i,xs,rfl⟩ := ih
      cases b
      · exact ⟨i+1,xs,by rw [List.replicate_succ,List.cons_append]⟩
      exact ⟨0,i::xs,rfl⟩
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp (List.count_pos_iff.mp active)
  obtain ⟨i,xs,eq⟩ := pieces (b++a)
  have cut : (true::b)++a = weave (i::xs) := by rw [List.cons_append,eq];rfl
  obtain ⟨pairs,singles,_⟩ := rows (i::xs)
  refine ⟨i::xs,?_,?_,?_⟩
  · rw [← pairs,← cut,List.count_append,List.count_append,Nat.add_comm]
  · rw [← singles,← cut,List.count_append,List.count_append,Nat.add_comm]
  intro H
  rw [rotate,cut,terrace,← cut,List.length_append,List.length_append,Nat.add_comm (true::b).length]

/-- Exact integer range over all orders with a prescribed mix. -/
theorem range (H a b r : Nat) (pos : 0 < a) :
    (∃ w : List Bool, w.count true = a ∧ w.count false = b ∧
      price H w = w.length + r) ↔ min b H ≤ r ∧ r ≤ min b (a*H) := by
  rw [← Bands.attained a b H r pos]
  constructor
  · rintro ⟨w,rfl,rfl,h⟩
    obtain ⟨xs,size,vol,price⟩ := diagram w pos
    exact ⟨xs,size,vol,Nat.add_left_cancel ((price H).symm.trans h)⟩
  rintro ⟨xs,rfl,rfl,rfl⟩
  exact ⟨weave xs,(rows xs).1,(rows xs).2.1,terrace ..⟩

theorem profile (x y : List Nat) :
    (∀ H, price H (weave x) = price H (weave y)) ↔
      (weave x).length = (weave y).length ∧ ∀ h, Bands.width id x h = Bands.width id y h := by
  simp only [terrace]
  exact Bands.separates ..


def pack (w : List Bool) :=
  List.replicate (w.count true) true ++ List.replicate (w.count false) false

theorem histogram (w : List Bool) : (pack w).Perm w := by
  rw [List.perm_iff_count]
  intro b
  cases b <;> simp [pack,List.count_replicate]

/-- Grouping cells is simultaneously optimal at *every* recovery
    depth, among all orderings of the same multiset. -/
theorem compact (H : Nat) {v w : List Bool} (mix : v.Perm w) :
    price H (pack w) ≤ price H v := by
  by_cases active : 0 < v.count true
  · have lo := (range H _ _ (price H v-v.length) active).mp
      ⟨v,rfl,rfl,by have := minimum H (lag H v) v;unfold price at *;omega⟩
    obtain ⟨a,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt active)
    have high : price H (pack w) = (pack w).length + min (v.count false) H := by
      rw [pack,← mix.count_eq true,← mix.count_eq false,eq,List.replicate_succ']
      rw [List.append_assoc,rotate]
      change price H (pulse _ ++ _) = _
      rw [price,gap,pairs]
      simp only [List.length_append,List.length_replicate,List.length_singleton]
      omega
    rw [high,(histogram w).length_eq,← mix.length_eq]
    have : v.length ≤ price H v := minimum ..
    omega
  have plain : ∀ u : List Bool, u.count true = 0 → u = List.replicate (u.count false) false := by
    intro u
    induction u with
    | nil => intro _;rfl
    | cons b u ih =>
      cases b <;> simp
      intro none
      rw [List.replicate_succ,← ih none]
  have eq : pack w = v := by
    rw [pack,← mix.count_eq true,← mix.count_eq false,show v.count true = 0 by omega]
    exact (plain v (by omega)).symm
  rw [eq];exact Nat.le_refl _

end Accelerando.Afterglow

namespace Accelerando.Inventory.Order
open Afterglow
variable {K V : Type} [DecidableEq K] [DecidableEq V] (q : Order K V) (s : State K V)

/-- One row per label. Repeated-output budgets can be certified
    entirely by pricing a single binary word at every depth. -/
noncomputable def ledger := weave (q.labels.map (q.n s))

omit [DecidableEq K] in
theorem translate (H : Nat) :
    q.debt s H + (q.ledger s).length = (q.wrong s).length + price H (q.ledger s) := by
  rw [ledger,terrace,debt]
  have eq : Bands.area id (q.labels.map (q.n s)) H = Bands.area (q.n s) q.labels H := by
    simp [Bands.area,demand,List.map_map,Function.comp_def]
  rw [eq];omega

theorem exchange (W M : Nat) : q.Feasible s W M ↔
    ∀ H, (q.wrong s).length + price H (q.ledger s) ≤ W+M*H+(q.ledger s).length := by
  simp only [frontier,← translate,Nat.add_le_add_iff_right]

end Accelerando.Inventory.Order
