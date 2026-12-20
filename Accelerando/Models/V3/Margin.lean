import Accelerando.Models.V3.Ladder

namespace Accelerando.V3.Anvil
open Mass Spur

variable {n d b : Nat} {x : Table n} {j : Fin 8}

theorem payable {w : Weight n} {due : Scalar.Port → Nat}
    (floor : ∀ p, b ≤ due p) (limit : ∀ i, w i ≤ 16 * 2^b)
    (size : n ≤ 16)
    (early : ∀ p, due p < b+4 → packet w (x.visible j) p ≤ 2^(due p))
    (first : ∀ p, due p ≤ b+4 → packet w (x.visible j) p ≤ 14 * 2^b)
    (next : ∀ p, packet w (x.visible j) p ≤ 26 * 2^b) :
    Margin b due (x.visible j) w := by
  refine ⟨floor,?_,first,fun p _ => next p,fun p => Nat.le_trans (next p) (by omega),?_⟩
  · intro p
    by_cases before : due p < b+4
    · exact early p before
    by_cases hit : due p = b+4
    · have := first p (Nat.le_of_eq hit)
      rw [hit,Nat.pow_add]
      omega
    have more := Nat.pow_le_pow_right (by decide : 0 < 2) (show b+5 ≤ due p by omega)
    rw [Nat.pow_add] at more
    exact Nat.le_trans (next p) (by omega)
  apply Nat.le_trans (mono (b := fun _ => 16 * 2^b) limit)
  rw [const]
  have := Nat.mul_le_mul_right (16 * 2^b) size
  omega

theorem single_margin (h : Issued x d 3) (size : n ≤ 16) (j : Fin 8) :
    Margin 4 x.reply (x.visible j) (x.ladder j 0 48) := by
  have max (p) : packet (x.ladder j 0 48) (x.visible j) p ≤ 2*112 :=
    Table.packet_le (x.counted j p) fun i _ => x.ceiling j 0 48 i
  refine payable x.minimum (fun i => Nat.le_trans (x.ceiling _ _ _ i) (by decide)) size
    ?_ (fun p _ => max p) (fun p => Nat.le_trans (max p) (by decide))
  intro p soon
  have lite : x.form p.1 ≠ .wide := fun e => Nat.not_le_of_gt soon (Table.large e)
  exact Table.alone_le lite fun i hit => Table.price h hit (by decide)

theorem shortage {x : Table 16} (h : Issued x d 3) (j : Fin 8) :
    1024 < total (x.ladder j 0 48) := by
  have := Table.volume h j 0 48
  omega

end Accelerando.V3.Anvil
