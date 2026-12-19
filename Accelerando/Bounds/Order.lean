import Accelerando.Core.Certificate

namespace Accelerando

variable {Trace Axis : Type}

/-- The axes may include inputs. Comparisons then hold pointwise, before
    any loss of information to a maximum, average or fitted tariff. -/
def NoMore (work : Trace → Axis → Nat) (a b : Trace) :=
  ∀ i, work a i ≤ work b i

instance {n : Nat} (work : Trace → Fin n → Nat) : DecidableRel (NoMore work) :=
  fun a b => inferInstanceAs (Decidable (∀ i, work a i ≤ work b i))

variable {work : Trace → Axis → Nat}

instance : Std.Refl (NoMore work) := ⟨fun _ _ => Nat.le_refl _⟩

instance : Trans (NoMore work) (NoMore work) (NoMore work) :=
  ⟨fun ab bc i => Nat.le_trans (ab i) (bc i)⟩

def Respects {Cost : Type} [LE Cost] (order : Trace → Trace → Prop)
    (price : Trace → Cost) := ∀ ⦃a b⦄, order a b → price a ≤ price b

/-- Every monotone price agrees on this direction iff each coordinate does. -/
theorem NoMore.iff_all {a b : Trace} : NoMore work a b ↔
    ∀ price : Trace → Nat, Respects (NoMore work) price → price a ≤ price b := by
  constructor
  · exact fun h _ mono => mono h
  · exact fun h i => h (fun t => work t i) (fun _ _ le => le i)

theorem NoMore.extend {Other : Type} (extra : Trace → Other → Nat) {a b : Trace} :
    NoMore (fun t => Sum.elim (work t) (extra t)) a b ↔
      NoMore work a b ∧ NoMore extra a b := by
  constructor
  · exact fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩
  · rintro ⟨old, added⟩ (i|j)
    · exact old i
    · exact added j

/-- No new scalar optimality claim needs an architecture-specific proof
    if the witness attains every coordinate minimum on one execution. -/
theorem NoMore.optimal {Code Cost : Type} [LE Cost]
    {realizes : Code → Trace → Prop} {eligible : Trace → Prop}
    {code : Code} {w : Trace} (run : realizes code w) (ok : eligible w)
    (least : ∀ t, eligible t → NoMore work w t)
    {price : Trace → Cost} (mono : Respects (NoMore work) price) :
    Optimal realizes eligible price code (price w) :=
  ⟨⟨w, run, ok, rfl⟩, fun t ht => mono (least t ht)⟩

/-- Keep the minima of a preorder. Equivalent alternatives all survive. -/
def frontier (r : Trace → Trace → Prop) [DecidableRel r] (xs : List Trace) :=
  xs.filter fun x => decide (∀ y ∈ xs, r y x → r x y)

variable {r : Trace → Trace → Prop} [DecidableRel r] {xs : List Trace} {x : Trace}

theorem mem_frontier :
    x ∈ frontier r xs ↔ x ∈ xs ∧ ∀ y ∈ xs, r y x → r x y := by
  simp [frontier]

/-- Pruning loses no attainable upper bound under any respecting price. -/
theorem frontier.covers [Std.Refl r] [Trans r r r] (mem : x ∈ xs) :
    ∃ y ∈ frontier r xs, r y x := by
  induction xs generalizing x with
  | nil => contradiction
  | cons a xs ih =>
    by_cases earlier : ∃ b ∈ xs, r b x
    · obtain ⟨b, hb, bx⟩ := earlier
      obtain ⟨y, hy, yb⟩ := ih hb
      obtain ⟨member, best⟩ := mem_frontier.mp hy
      have yx := Trans.trans yb bx
      by_cases better : r a y ∧ ¬ r y a
      · refine ⟨a, mem_frontier.mpr ⟨List.mem_cons_self, ?_⟩, Trans.trans better.1 yx⟩
        intro z hz za
        rcases List.mem_cons.mp hz with rfl | tail
        · exact za
        · exact absurd (Trans.trans (best z tail (Trans.trans za better.1)) za) better.2
      · refine ⟨y, mem_frontier.mpr ⟨List.mem_cons_of_mem _ member, ?_⟩, yx⟩
        intro z hz zy
        rcases List.mem_cons.mp hz with rfl | tail
        · exact Decidable.byContradiction fun neg => better ⟨zy, neg⟩
        · exact best z tail zy
    · have self := Std.Refl.refl (r := r) x
      have eq := (List.mem_cons.mp mem).resolve_right fun h => earlier ⟨x, h, self⟩
      subst a
      refine ⟨x, mem_frontier.mpr ⟨mem, ?_⟩, self⟩
      intro z hz zx
      rcases List.mem_cons.mp hz with rfl | tail
      · exact zx
      · exact absurd ⟨z, tail, zx⟩ earlier

end Accelerando
