import Accelerando.Bounds.Lease

namespace Accelerando.Inventory
variable {K V : Type} [DecidableEq K]
    {stock : V → Prop} {fresh : V → V → Prop} {x y : K → V} {r : Inventory K V}

/-- The adversary needs novel, pairwise distinct target values, not
    distinct *source* locations. -/
structure Rich (keys : List K) (stock : V → Prop) (fresh : V → V → Prop)
    (x y : K → V) : Prop where
  separate : (keys.map y).Nodup
  novel : ∀ k ∈ keys, ¬stock (y k)
  changed : ∀ k ∈ keys, x k ≠ y k
  total : ∀ k ∈ keys, fresh (x k) (y k)

structure Cut (n w m : Nat) : Prop where
  stores : n ≤ w
  combined : 2*n ≤ w + m

theorem Covers.cut (paid : r.Covers stock fresh x y) {keys : List K}
    (h : Rich keys stock fresh x y) : Cut keys.length r.touches.length r.mints.length := by
  classical
  let q : Order K V := ⟨keys,y,fresh,keys.map y,
    (List.pairwise_map.mp h.separate).imp fun ne eq => ne (congrArg y eq),
    h.separate,fun _ hi => List.mem_map_of_mem hi⟩
  let s : State K V := ⟨x,stock⟩
  have wrong : q.wrong s = keys := List.filter_eq_self.mpr fun k hi =>
    bne_iff_ne.mpr (h.changed k hi)
  have claims : q.claims s = keys := by
    rw [Order.claims,wrong]
    exact List.filter_eq_self.mpr fun k hi => decide_eq_true ⟨h.total k hi,h.novel k hi⟩
  have price : keys.length ≤ Bands.area (q.n s) q.labels 1 := by
    have full : demand (fun _ : V => 1) q.labels = keys.length := by
      simp [demand,List.map_const',q,Function.comp_def]
    rw [← full]
    exact demand_mono fun v mem => by
      dsimp only [Order.n]
      rw [claims]
      have pos := List.count_pos_iff.mpr mem
      change 0 < (keys.map q.target).count v at pos
      omega
  have two := q.lower s (fun _ _ => rfl) paid 1
  have one := q.lower s (fun _ _ => rfl) paid 0
  rw [Order.debt,wrong,Nat.mul_zero] at one
  rw [Order.debt,wrong,Nat.mul_one] at two
  exact ⟨by omega,by omega⟩

variable {n w m : Nat}

theorem Cut.increase (h : Cut n w m) {u v : Nat} (a : w ≤ u) (b : m ≤ v) : Cut n u v :=
  ⟨Nat.le_trans h.stores a,Nat.le_trans h.combined (Nat.add_le_add a b)⟩

theorem Cut.excess (h : Cut n w m) {a b : Nat} (order : b ≤ a) :
    w*a + m*b = n*(a+b) + (w-n)*(a-b) + (w+m-2*n)*b := by
  have owe := Nat.mul_le_mul_right b h.combined
  have pay := Nat.mul_le_mul_right (a-b) h.stores
  have base := Nat.mul_le_mul_left n order
  have spent := Nat.mul_le_mul_left w order
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm 2] at owe
  rw [Nat.mul_sub,Nat.mul_sub] at pay
  rw [Nat.mul_add,Nat.sub_mul,Nat.mul_sub,Nat.mul_sub,Nat.sub_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm 2]
  omega

/-- The two extreme trades are n writes with n mints, or 2n
    writes and no mints. -/
theorem Cut.price (h : Cut n w m) (a b : Nat) : n*(a+min a b) ≤ w*a + m*b := by
  let t := min a b
  have lo := Nat.mul_le_mul_right (a-t) h.stores
  have sum := Nat.mul_le_mul_right t h.combined
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm 2] at sum
  rw [Nat.mul_sub,Nat.mul_sub] at lo
  have wl := Nat.mul_le_mul_left w (show t ≤ a from Nat.min_le_left a b)
  have l := Nat.mul_le_mul_left n (show t ≤ a from Nat.min_le_left a b)
  have r := Nat.mul_le_mul_left m (show t ≤ b from Nat.min_le_right a b)
  rw [Nat.mul_add]
  dsimp only [t] at *
  omega

theorem Cut.rigid (h : Cut n w m) {a b : Nat} (costly : b < a)
    (tight : w*a + m*b ≤ n*(a+b)) : w = n ∧ (0 < b → m = n) := by
  have lower := Nat.mul_le_mul_right b h.combined
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm 2] at lower
  rw [Nat.mul_add] at tight
  have eq : w = n := by
    have := h.stores
    by_cases q : n < w
    · have step := Nat.mul_lt_mul_of_pos_right q (show 0 < a-b from by omega)
      rw [Nat.mul_sub,Nat.mul_sub] at step
      omega
    omega
  subst w
  refine ⟨rfl,fun pos => ?_⟩
  have := Nat.le_of_mul_le_mul_right (show m*b ≤ n*b by omega) pos
  have := h.combined
  omega

end Inventory
end Accelerando
