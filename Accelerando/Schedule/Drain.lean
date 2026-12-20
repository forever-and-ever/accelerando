import Accelerando.Schedule.Arbiter

namespace Accelerando.Joint.Arbiter

variable {T R : Type} [DecidableEq R] (m : Model T R) (a : Intake T R)

/-- A transmission law may impose extra conditions on a placement.
    It is checked at the exit; it is not available to the controller. -/
def audited (accept : T → Plan R → Bool) : Clock T where
  meets x d := ∃ p, result m a x d = some p ∧
    Legal m.supply .single (m.lower x) p ∧ accept x p ∧ Done p d
  later := by
    rintro x u v ⟨p,ok,legal,paid,within⟩ later
    exact ⟨p,stable m a ok later,legal,paid,fun s h => Nat.le_trans (within s h) later⟩

theorem audited_refines (accept : T → Plan R → Bool) :
    (audited m a accept).Refines (m.clock (fun x p => accept x p)) := by
  rintro x d ⟨p,_,legal,paid,within⟩
  exact ⟨p,legal,paid,within⟩

def reaches (accept : T → Plan R → Bool) (x : T) (d : Nat) :=
  (result m a x d).any fun p => decide (Legal m.supply .single (m.lower x) p) &&
    accept x p && decide (Done p d)

theorem reaches_iff (accept : T → Plan R → Bool) (x : T) (d : Nat) :
    reaches m a accept x d ↔ (audited m a accept).meets x d := by
  unfold reaches
  change _ ↔ ∃ p, result m a x d = some p ∧ _
  cases result m a x d <;> simp [and_assoc]

end Accelerando.Joint.Arbiter

namespace Accelerando.Joint

/-- Produce one offer per incoming instruction group. Make the prefix
    visible to the constructor by construction rather than asking it to
    ignore the suffix. -/
def feedGroups {A R : Type} (extra : Nat)
    (offer : List A → Nat → Arbiter.Offers R) (xs : List A) :=
  let width := extra+1
  (List.range ((xs.length+extra)/width)).map fun k =>
    let past := xs.take (width*(k+1))
    (List.range (past.length - k*width)).flatMap fun i => offer past (k*width+i)

theorem feedGroups_prefix {A R : Type} {xs ys : List A} {extra k : Nat}
    (offer : List A → Nat → Arbiter.Offers R)
    (eq : xs.take ((extra+1)*(k+1)) = ys.take ((extra+1)*(k+1))) :
    Arbiter.feed (feedGroups extra offer xs) k =
      Arbiter.feed (feedGroups extra offer ys) k := by
  have bound := congrArg List.length eq
  rw [List.length_take,List.length_take] at bound
  have length : k < (xs.length+extra)/(extra+1) ↔ k < (ys.length+extra)/(extra+1) := by
    rw [← Nat.succ_le_iff,← Nat.succ_le_iff,Nat.le_div_iff_mul_le (by omega),
        Nat.le_div_iff_mul_le (by omega),Nat.succ_eq_add_one,Nat.mul_comm (k+1)]
    omega
  unfold Arbiter.feed feedGroups
  by_cases lt : k < (xs.length+extra)/(extra+1)
  · have other := length.mp lt
    rw [List.getElem?_eq_getElem (by simpa using lt),List.getElem?_eq_getElem (by simpa using other)]
    simp only [List.getElem_map,List.getElem_range,eq]
  have other := mt length.mpr lt
  rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt lt),
      List.getElem?_eq_none (by simpa using Nat.le_of_not_gt other)]

end Accelerando.Joint
