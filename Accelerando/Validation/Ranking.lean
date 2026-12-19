import Accelerando.Bounds.Order
import Accelerando.Validation.Collision

namespace Accelerando.Validation

variable {Sample : Type} {r s : Sample → Sample → Prop}
    {xs : List Sample} {time : Sample → Nat} {p q : Nat}

/-- On every pair whose order is forced, the preferred member takes
    at most p/q times as long. In particular ties must work both ways. -/
def Ranked (xs : List Sample) (time : Sample → Nat) (p q : Nat)
    (order : Sample → Sample → Prop) :=
  ∀ a ∈ xs, ∀ b ∈ xs, order a b → q * time a ≤ p * time b

/-- Releasing comparisons cannot create a forced inversion. -/
theorem Ranked.refine (safe : Ranked xs time p q r)
    (finer : ∀ a b, s a b → r a b) : Ranked xs time p q s :=
  fun a ha b hb h => safe a ha b hb (finer a b h)

/-- Even a uniform two-sided price guarantee pays twice when choosing
    between implementations. -/
theorem Ranked.ofFits {score : Sample → Nat}
    (ok : ∀ a ∈ xs, Fits p q (score a) (time a)) :
    Ranked xs time (p * p) (q * q) (fun a b => score a ≤ score b) := by
  intro a ha b hb le
  rw [Nat.mul_assoc, Nat.mul_assoc]
  have upper := Nat.mul_le_mul_left q (Nat.le_trans (ok a ha).1 (Nat.mul_le_mul_left p le))
  rw [Nat.mul_left_comm q p] at upper
  exact Nat.le_trans upper (Nat.mul_le_mul_left p (ok b hb).2)

variable [DecidableRel r]

/-- Worst observed predecessor, or zero if there is none. -/
def envelope (r : Sample → Sample → Prop) [DecidableRel r]
    (time : Sample → Nat) (b : Sample) : List Sample → Nat
  | [] => 0
  | a::as => if r a b then max (time a) (envelope r time b as)
             else envelope r time b as

theorem envelope_le {k limit : Nat} {b : Sample} :
    k * envelope r time b xs ≤ limit ↔ ∀ a ∈ xs, r a b → k * time a ≤ limit := by
  induction xs with
  | nil => simp [envelope]
  | cons a as ih =>
    by_cases h : r a b
    · rw [envelope, if_pos h, ← Nat.mul_max_mul_left, Nat.max_le, ih]
      simp [h]
    · simp [envelope, h, ih]

private theorem contributes {a b : Sample} (mem : a ∈ xs) (le : r a b) :
    time a ≤ envelope r time b xs := by
  have h := (envelope_le (k := 1) (xs := xs) (time := time) (b := b) (r := r)).mp
    (Nat.le_refl _) a mem le
  simpa using h

theorem envelope_mono [Trans r r r] :
    Respects r (fun b => envelope r time b xs) := by
  intro a b ab
  have h : 1 * envelope r time a xs ≤ envelope r time b xs := by
    apply envelope_le.mpr
    intro c hc ca
    rw [Nat.one_mul]
    exact contributes hc (Trans.trans ca ab)
  simpa using h

/-- Exact finite-sample criterion. The reverse implication constructs
    a score from these data, not a forecast for unseen implementations. -/
theorem rankable_iff [Std.Refl r] [Trans r r r] :
    (∃ score : Sample → Nat, Respects r score ∧
      Ranked xs time p q (fun a b => score a ≤ score b)) ↔ Ranked xs time p q r := by
  constructor
  · rintro ⟨_, mono, safe⟩
    exact safe.refine fun _ _ h => mono h
  · intro safe
    refine ⟨fun b => envelope r time b xs, envelope_mono, ?_⟩
    intro a ha b hb le
    have left : time a ≤ envelope r time a xs := contributes ha (Std.Refl.refl a)
    exact Nat.le_trans (Nat.mul_le_mul_left q (Nat.le_trans left le))
      (envelope_le.mpr fun c hc cb => safe c hc b hb cb)

/-- Keep the two offending cases, not only a failed aggregate. -/
def inversions (xs : List Sample) (time : Sample → Nat) (p q : Nat)
    (r : Sample → Sample → Prop) [DecidableRel r] : List (Sample × Sample) :=
  xs.flatMap fun a =>
    (xs.filter fun b => decide (r a b ∧ p * time b < q * time a)).map (a, ·)

theorem mem_inversions {a b : Sample} :
    (a, b) ∈ inversions xs time p q r ↔
      a ∈ xs ∧ b ∈ xs ∧ r a b ∧ p * time b < q * time a := by
  simp only [inversions, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  grind

theorem clean_iff : inversions xs time p q r = [] ↔ Ranked xs time p q r := by
  constructor
  · intro clean a ha b hb ab
    apply Nat.le_of_not_lt
    intro bad
    have h := mem_inversions.mpr ⟨ha, hb, ab, bad⟩
    rw [clean] at h
    contradiction
  · intro safe
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨a, b⟩ h
    obtain ⟨ha, hb, ab, bad⟩ := mem_inversions.mp h
    exact Nat.not_lt_of_ge (safe a ha b hb ab) bad

/-- To repair a basis by appending a coordinate, it must separate every
    forced inversion in the correct direction. A new tie does not suffice. -/
theorem repair_iff (extra : Sample → Nat) :
    Ranked xs time p q (fun a b => r a b ∧ extra a ≤ extra b) ↔
    ∀ a b, (a, b) ∈ inversions xs time p q r → extra b < extra a := by
  constructor
  · intro safe a b mem
    obtain ⟨ha, hb, ab, bad⟩ := mem_inversions.mp mem
    exact Nat.lt_of_not_ge fun le => Nat.not_lt_of_ge (safe a ha b hb ⟨ab, le⟩) bad
  · rintro separate a ha b hb ⟨ab, le⟩
    exact Nat.le_of_not_lt fun bad =>
      Nat.not_lt_of_ge le (separate a b (mem_inversions.mpr ⟨ha, hb, ab, bad⟩))

private def ratio (time : Sample → Nat) (pair : Sample × Sample) : Rat :=
  time pair.1 / (time pair.2 : Rat)

/-- A pair attaining the largest forced slowdown, or none at parity. -/
def worst (xs : List Sample) (time : Sample → Nat) (r : Sample → Sample → Prop)
    [DecidableRel r] : Option (Sample × Sample) :=
  (inversions xs time 1 1 r).maxOn? (ratio time)

private theorem cross {a b c d : Nat} (left : 0 < b) (right : 0 < d)
    (le : (a : Rat) / b ≤ (c : Rat) / d) : d * a ≤ c * b := by
  have hb := Rat.natCast_pos.mpr left
  have hd := Rat.natCast_pos.mpr right
  have h := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt hb)) (Rat.le_of_lt hd)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hb), Rat.mul_assoc, Rat.mul_comm (b : Rat),
    ← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hd)] at h
  rwa [Nat.mul_comm d a, ← Rat.natCast_le_natCast, Rat.natCast_mul, Rat.natCast_mul]

/-- The reported comparison is necessary and its exact ratio suffices
    for *every* forced comparison. -/
theorem worst_spec (positive : ∀ a ∈ xs, 0 < time a) :
    match worst xs time r with
    | none => Ranked xs time 1 1 r
    | some (a, b) => a ∈ xs ∧ b ∈ xs ∧ r a b ∧ time b < time a ∧
        Ranked xs time (time a) (time b) r := by
  unfold worst
  by_cases h : inversions xs time 1 1 r = []
  · rw [h]
    exact clean_iff.mp h
  · rw [List.maxOn?_eq_some_maxOn h]
    generalize eq : (inversions xs time 1 1 r).maxOn (ratio time) h = winner
    obtain ⟨a, b⟩ := winner
    have mem : (a, b) ∈ inversions xs time 1 1 r := eq ▸ List.maxOn_mem
    obtain ⟨ha, hb, ab, gap⟩ := mem_inversions.mp mem
    simp only [Nat.one_mul] at gap
    refine ⟨ha, hb, ab, gap, ?_⟩
    intro c hc d hd cd
    by_cases le : time c ≤ time d
    · exact Nat.mul_le_mul (Nat.le_of_lt gap) le
    · have bad : (c, d) ∈ inversions xs time 1 1 r :=
        mem_inversions.mpr ⟨hc, hd, cd, by simpa using Nat.lt_of_not_ge le⟩
      have large := List.le_apply_maxOn_of_mem (f := ratio time) bad
      rw [eq] at large
      exact cross (positive d hd) (positive b hb) large

end Accelerando.Validation
