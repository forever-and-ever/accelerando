import Accelerando.Schedule.Balance

namespace Accelerando.Joint.Overhang

/-- Local transitions with arbitrary, possibly long-lived, reservations. -/
abbrev Graph (S R : Type) := S → S → Nat → Supply R → Prop
abbrev Table (S R : Type) := S → Supply R

variable {S R : Type} {g : Graph S R} {cap : R → Nat} {p : Table S R}
  {x y : S} {n : Nat} {a f : Supply R}

def roll (a : Supply R) (n : Nat) (f : Supply R) : Supply R :=
  fun r t => a r (n+t) + f r (n+t)

inductive Owed (g : Graph S R) : S → Supply R → Prop where
  | empty (x : S) : Owed g x (fun _ _ => 0)
  | step {x y : S} {n : Nat} {a f : Supply R} : Owed g x a → g x y n f → Owed g y (roll a n f)

/-- The next edge and *every* reservation still outstanding must fit,
    including all work which would drain after the final transition. -/
def Safe (g : Graph S R) (cap : R → Nat) :=
  ∀ x a, Owed g x a → ∀ y n f, g x y n f → ∀ r t, a r t + f r t ≤ cap r

def ceiling (cap : R → Nat) (a : Supply R) (n : Nat) : Supply R :=
  fun r t => if t < n then cap r else a r (t-n)

structure Potential (g : Graph S R) (cap : R → Nat) (p : Table S R) : Prop where
  bounded : ∀ x r t, p x r t ≤ cap r
  localLaw : ∀ {x y n f}, g x y n f → ∀ r t, p x r t + f r t ≤ ceiling cap (p y) n r t

theorem Potential.majorizes (valid : Potential g cap p) (past : Owed g x a) :
    ∀ r t, a r t ≤ p x r t := by
  induction past with
  | empty => exact fun _ _ => Nat.zero_le _
  | @step x y n a f _ arc ih =>
    intro r t
    have h := valid.localLaw arc r (n+t)
    rw [ceiling,if_neg (by omega),Nat.add_sub_cancel_left] at h
    exact Nat.le_trans (Nat.add_le_add_right (ih r _) _) h

theorem Potential.safe (valid : Potential g cap p) : Safe g cap := by
  intro x a past y n f arc r t
  have hit := Nat.le_trans (Nat.add_le_add_right (valid.majorizes past r t) _)
    (valid.localLaw arc r t)
  unfold ceiling at hit
  split at hit
  · exact hit
  exact Nat.le_trans hit (valid.bounded ..)

/-- A maximum over *paths*, not a maximum over the graph's states.
    Only the selected coordinate needs a finite bound. -/
private theorem peak {X : Type} (P : X → Prop) (entry : ∃ z, P z) (v : X → Nat)
    (bound : Nat) (small : ∀ z, P z → v z ≤ bound) :
    ∃ z, P z ∧ ∀ u, P u → v u ≤ v z := by
  induction bound with
  | zero =>
    obtain ⟨z,h⟩ := entry
    exact ⟨z,h,fun u ok => Nat.le_trans (small u ok) (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases hit : ∃ z, P z ∧ v z = n+1
    · obtain ⟨z,h,m⟩ := hit
      exact ⟨z,h,fun u ok => Nat.le_trans (small u ok) (Nat.le_of_eq m.symm)⟩
    exact ih fun z h => Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne (small z h)
      fun eq => hit ⟨z,h,eq⟩)

theorem Safe.least (ok : Safe g cap) :
    ∃ p, Potential g cap p ∧ ∀ q, Potential g cap q → ∀ x r t, p x r t ≤ q x r t := by
  have fits (x : S) (r : R) (t : Nat) (a : Supply R) (h : Owed g x a) : a r t ≤ cap r := by
    cases h with
    | empty => exact Nat.zero_le _
    | step hist edge => exact ok _ _ hist _ _ _ edge _ _
  let best (x : S) (r : R) (t : Nat) :=
    peak (Owed g x) ⟨_,.empty x⟩ (fun a => a r t) (cap r) (fits x r t)
  let p : Table S R := fun x r t => (best x r t).choose r t
  refine ⟨p,⟨?_,?_⟩,?_⟩
  · exact fun x r t => fits x r t (best x r t).choose (best x r t).choose_spec.1
  · intro x y n f e r t
    have h := (best x r t).choose_spec.1
    unfold ceiling
    split
    · exact ok _ _ h _ _ _ e r t
    have next := (best y r (t-n)).choose_spec.2 _ (.step h e)
    simpa only [roll,Nat.add_sub_of_le (by omega : n ≤ t)] using next
  exact fun q cert x r t => cert.majorizes (best x r t).choose_spec.1 r t

theorem exact_iff : Safe g cap ↔ ∃ p, Potential g cap p :=
  ⟨fun h => h.least.imp fun _ => And.left,fun ⟨_,ok⟩ => ok.safe⟩

variable [DecidableEq R]

def tabulate (debt : S → List (Draw R)) (x : S) := load (debt x)

/-- One sparse check per transition. Empty cells need no inequalities,
    but *old* obligations count even if the new tile spends nothing. -/
theorem sparse {debt : S → List (Draw R)}
    (bounded : ∀ x, Fits (fun r _ => cap r) (debt x))
    (localLaw : ∀ {x y n f}, g x y n f → ∃ ds,
      f = load ds ∧ Fits (ceiling cap (load (debt y)) n) (debt x ++ ds)) :
    Potential g cap (tabulate debt) := by
  refine ⟨bounded,?_⟩
  intro x y n f edge r t
  obtain ⟨ds,rfl,ok⟩ := localLaw edge
  rw [tabulate,← load_append]
  exact ok r t

theorem Potential.cover (valid : Potential g cap p) {plan : Plan R}
    (edge : g x y n (Pays.invoice plan)) (start : Nat) :
    Pays (ceiling cap (p x) start) (ceiling cap (p y) (start+n))
      (plan.map (Slot.delay start)) := by
  intro r t
  change _ + Pays.invoice _ r t ≤ _
  rw [Pays.translate]
  have due := valid.localLaw edge r (t-start)
  unfold Pays.shift ceiling at *
  by_cases before : t < start
  · rw [if_pos before,if_neg (by omega),if_pos (by omega),Nat.add_zero]
    exact Nat.le_refl _
  rw [if_neg before,if_pos (by omega)]
  simpa only [Nat.sub_sub,show t-start < n ↔ t < start+n by omega] using due

theorem Potential.settled (valid : Potential g cap p) {plan : Plan R} {a b : Nat}
    (paid : Pays (ceiling cap (p x) a) (ceiling cap (p y) b) plan) :
    Fits (fun r _ => cap r) (footprint .single plan) := by
  intro r t
  have credit := Nat.le_trans (Nat.le_add_left _ _) (paid r t)
  unfold ceiling at credit
  split at credit
  · exact credit
  exact Nat.le_trans credit (valid.bounded ..)

end Accelerando.Joint.Overhang
