import Accelerando.Models.V3.Crosswind
import Accelerando.Models.V3.Sale

namespace Accelerando.V3.Anvil
open AArch64.Anvil Mass Spur

namespace Hedge

def allot (b : Bool) := if b then 12 else 13

def sufficient (k : Nat) (b g : Bool) :=
  let s := 10-k
  let r := rates k b g
  2^11 < 2^s*allot b + r.lower b g ∧
    r.price g s = 0 ∧ ∀ t : Fin 12, s ≤ t.val →
      2^s + r.price g t.val + 2*Stake.spread s (2^s) (t.val-4) ≤ 2^t.val

instance (k : Nat) (b g : Bool) : Decidable (sufficient k b g) := by
  unfold sufficient; infer_instance

theorem threshold {k : Nat} (b g : Bool) (low : 3 ≤ k) (high : k < 6) :
    sufficient k b g := by
  rcases (show k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl|rfl|rfl <;>
    cases b <;> cases g <;> decide +kernel

variable {S A : Type} {d f : Nat} {b : Bool} {x y : Desk}

theorem breach (h : Dual x y d f b) (j : Fin 8) (a : Record) (e : Wire S A)
    (speed : e.ready (skyline x y) ≤ 11) :
    ∃ i, ¬e.screen a x.served (allot b) 6 j i := by
  let z := e.wire a
  let k := z.radius (allot b) 6
  have low : 3 ≤ k := z.radius_low (by decide) (by cases b <;> decide)
  obtain ⟨high,_,fee⟩ := z.radius_spec (allot b) 6
  have absent : ∃ i, ¬Cone.view (x.visible j) (e.exposed k) i := by
    by_cases last : k = 6
    · obtain ⟨w,margin,large⟩ := incompatible h.base h.narrow h.same j
      rw [last]
      exact Expr.missing (x := a) (Stake.free (s := 4) a margin) speed rfl
        (by rw [Nat.zero_mul,Nat.zero_add]; exact large)
    let s := 10-k
    let r := rates k b (giant x)
    obtain ⟨price,free,fits⟩ := threshold b (giant x) low (by omega : k < 6)
    have paid : Stake (c := 8) (V := BitVec 8) (S := S) (A := A)
        s 11 (2^s) (skyline x y) (x.visible j) (r.row x y j b) := by
      refine Stake.build (Nat.le_refl _) (fun p early i hit => ?_) (fun t l u p early => ?_)
      · have cost := Nat.le_trans (Spur.contains (w := r.row x y j b) (seen := x.visible j) hit)
          (r.quote h early)
        exact Nat.eq_zero_of_le_zero (Nat.le_trans cost (Nat.le_of_eq free))
      exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (r.quote h early) _) _)
        (fits ⟨t,by omega⟩ l)
    exact Expr.missing (x := a) paid speed (by dsimp only [s,k] at *; omega)
      (Nat.lt_of_lt_of_le price (Nat.add_le_add
        (Nat.mul_le_mul_left _ (fee (show k < 6 by omega))) (r.volume j h)))
  obtain ⟨i,miss⟩ := absent
  exact ⟨i,fun hit => miss ((e.reach _ _ _ _ _ _).mp hit)⟩

end Hedge

def mutiny : Sale := ⟨50,46,fun l => Hedge.allot (decide (l = 8)),6⟩

theorem mutiny.funded : mutiny.Funded (2^63 + 2^61) := by
  have check : ∀ g : Fin 43, mutiny.ceiling 8 g.val ≤ 2^63+2^61 ∧
      mutiny.ceiling 9 g.val ≤ 2^63+2^61 := by decide +kernel
  apply Sale.funded mutiny (fun g h => check ⟨g,Nat.lt_succ_of_le h⟩)
  intro l hi
  simp [mutiny,show l ≠ 8 by omega]

theorem five {S Y : Type} {target : Record → Y}
    (useful : Puncture.Recovers target) (p : Contender 16 S) (r : File S)
    (answer : S → Y) (ok : ∀ x, answer (run x p r).value = target x)
    (fast : ∀ x, Aperture 5 4 (run x p r).path 10)
    (quick : ∀ x, Oracle 3 (run x p r).path 11) : False := by
  apply Nat.not_le_of_gt (by decide +kernel : 2^mutiny.branches + (2^63+2^61) < (2^8)^8)
  apply mutiny.demand p r answer ok useful
  intro a
  apply mutiny.stock p r answer ok useful mutiny.funded (by decide) (by decide)
    (by decide) (by decide) (fast a)
  intro x d h path late early full
  obtain ⟨plan,f,slim,live⟩ := quick a
  let y : Table 16 := ⟨(run a p r).path,plan⟩
  have paid : Paid y (compile p r) a 11 0 := execute slim.jobs live
  let b := decide ((first p r a 50).loads.length = 8)
  have dual : Hedge.Dual x y d f b := by
    refine ⟨h,slim,path,fun yes i s hit low => ?_⟩
    have few := of_decide_eq_true yes
    exact Table.eight h path early late full few i (Nat.lt_of_not_ge fun high =>
      Nat.not_le_of_gt low (late i s hit high))
  intro j
  exact Hedge.breach dual j a _ (Nat.le_trans (Expr.span _ _ _ 1)
    (Nat.max_le.mpr ⟨Nat.succ_le_succ early,paid.deadline⟩))

end Accelerando.V3.Anvil
