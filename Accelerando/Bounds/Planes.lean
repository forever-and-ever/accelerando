import Accelerando.Bounds.Census

namespace Accelerando.Planes
open Census

def binary : Code Bool 2 where
  rank b := ⟨b.toNat,b.toNat_lt⟩
  read k := k == 1
  left b := by cases b <;> rfl
  right := by decide

/-- Product packing on disjoint supports. Each choice may light many
    planes, or none. No representation of the product is assumed. -/
theorem pack {A I : Type} {n w : Nat} (messages : Code A n)
    (emit : A → I → Fin w → Bool)
    (separate : ∀ a b i j k, emit a i k → emit b j k → i = j)
    (inject : ∀ a b, (∀ i k, emit a i k = emit b i k) → a = b) :
    n ≤ 2^w := by
  classical
  let union (a : A) (k : Fin w) := decide (∃ i, emit a i k)
  refine messages.count (binary.array w) union ?_
  have recover {a b : A} (same : union a = union b) (i : I) (k : Fin w)
      (lit : emit a i k) : emit b i k := by
    have bit : union b k = true := by
      rw [← same]; exact decide_eq_true (show ∃ j, emit a j k from ⟨i,lit⟩)
    obtain ⟨j,hot⟩ := of_decide_eq_true bit
    exact separate a b i j k lit hot ▸ hot
  intro a b same
  exact inject a b fun i k => Bool.eq_iff_iff.mpr ⟨recover same i k,recover same.symm i k⟩

/-- One bank of binary switches disjoint from a further alphabet.
    The latter need not have a power-of-two number of symbols. -/
theorem bank {m n w : Nat} {A : Type} (alphabet : Code A n)
    (switch : Fin m → Fin w → Bool) (letter : A → Fin w → Bool)
    (used : ∀ i, ∃ k, switch i k)
    (alone : ∀ i j k, switch i k → switch j k → i = j)
    (apart : ∀ i a k, switch i k → letter a k → False)
    (distinct : ∀ a b, letter a = letter b → a = b) :
    2^m*n ≤ 2^w := by
  let emit (a : (Fin m → Bool) × A) (i : Option (Fin m)) (k : Fin w) :=
    match i with
    | none => letter a.2 k
    | some j => a.1 j && switch j k
  refine pack ((binary.array m).pair alphabet) emit ?_ ?_
  · rintro a b (_|i) (_|j) k hi hj
    · rfl
    · exact (apart j _ k (Bool.and_eq_true_iff.mp hj).2 hi).elim
    · exact (apart i _ k (Bool.and_eq_true_iff.mp hi).2 hj).elim
    exact congrArg some (alone i j k (Bool.and_eq_true_iff.mp hi).2
      (Bool.and_eq_true_iff.mp hj).2)
  intro a b same
  refine Prod.ext (funext fun i => ?_) (distinct _ _ (funext (same none)))
  obtain ⟨k,hot⟩ := used i
  simpa [emit,hot] using same (some i) k

/-- A Boolean rank-one tensor per output bit. -/
structure Tables (X Y Z : Type) (w : Nat) where
  a : X → Fin w → Bool
  b : Y → Fin w → Bool
  c : Z → Fin w → Bool

abbrev Point (X Y Z : Type) := X × Y × Z

namespace Tables
variable {X Y Z : Type} {w : Nat} (t : Tables X Y Z w) {p q r : Point X Y Z}

def bits (p : Point X Y Z) (k : Fin w) :=
  t.a p.1 k && t.b p.2.1 k && t.c p.2.2 k

def residual (base : Fin w → Bool) (p : Point X Y Z) (k : Fin w) :=
  t.bits p k && !base k

def mix (p q r : Point X Y Z) :=
  (r.1 = p.1 ∨ r.1 = q.1) ∧ (r.2.1 = p.2.1 ∨ r.2.1 = q.2.1) ∧
    (r.2.2 = p.2.2 ∨ r.2.2 = q.2.2)

instance [DecidableEq X] [DecidableEq Y] [DecidableEq Z] : Decidable (mix p q r) := by
  unfold mix; infer_instance

theorem planted (k : Fin w) (u : t.bits p k) (v : t.bits q k) (cut : mix p q r) :
    t.bits r k := by
  simp only [bits,Bool.and_eq_true] at u v ⊢
  unfold mix at cut
  grind

theorem clash {base : Fin w → Bool} (hit : t.bits r = base) (cut : mix p q r)
    (k : Fin w) (u : t.residual base p k) (v : t.residual base q k) : False := by
  simp only [residual,Bool.and_eq_true,Bool.not_eq_true'] at u v
  have yes := t.planted k u.1 v.1 cut
  rw [hit,u.2] at yes
  contradiction

theorem restore {base : Fin w → Bool} (x y z : Point X Y Z)
    (hit : t.bits x = base) (hot : t.bits y = base) (set : t.bits z = base)
    (coords : x.1 = p.1 ∧ y.2.1 = p.2.1 ∧ z.2.2 = p.2.2) (k : Fin w) :
    (base k || t.residual base p k) = t.bits p k := by
  cases h : base k
  · simp [residual,h]
  have extract {v} (e : t.bits v = base) : t.bits v k := (congrFun e k).trans h
  have a := extract hit
  have b := extract hot
  have c := extract set
  simp only [bits,Bool.and_eq_true] at a b c
  simp only [Bool.true_or,bits,Bool.true_eq,Bool.and_eq_true]
  grind

end Tables
end Accelerando.Planes
