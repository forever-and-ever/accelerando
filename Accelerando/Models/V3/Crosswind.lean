import Accelerando.Models.V3.Twins

namespace Accelerando.V3.Anvil.Hedge
open Spur Mass

/-- A step tariff for the joint deadline. The four indicators
    correspond to replies that miss ticks 5,6,7,8 respectively. -/
structure Rates where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def rates (cut : Nat) (twins giant : Bool) : Rates :=
  if cut = 3 then ⟨0,0,128,0⟩
  else if cut = 4 then ⟨0,64,128,if twins then 0 else if giant then 32 else 256⟩
  else ⟨32,64,128,if twins then 0 else if giant then 16 else 240⟩

def third (x y : Desk) (j : Fin 8) (twins : Bool) :=
  if twins then y.twins j else x.first j 3

/-- On the small-load branch we can charge pairs on the thinner
    processor. It is enough to know which jobs can contribute. -/
structure Dual (x y : Desk) (d e : Nat) (twins : Bool) : Prop where
  base : Issued x d 4
  narrow : Issued y e 3
  same : x.events = y.events
  pair : twins → ∀ i s, x.slots[i]? = some s → s.start < 10 → x.form i ≠ .single

def giant (x : Desk) := decide (0 < x.early.length)

variable {x y : Desk} {j : Fin 8} {d e t : Nat} {p : Scalar.Port} {i : Row} {b : Bool}

theorem Dual.seven (h : Dual x y d e b) (hit : i ∈ x.visible j p)
    (early : skyline x y p ≤ 7) : i ∈ third x y j b := by
  unfold skyline at early
  rw [third]
  split
  · next twin =>
    obtain ⟨s,ticket,time⟩ := Table.slot h.base hit
    have no := h.pair twin p.1 s ticket (by omega)
    have form : y.form p.1 = x.form p.1 := by simp [Table.form,Table.path,h.same]
    have eq : y.visible j p = x.visible j p := by simp [Table.visible,Table.served,Table.path,h.same]
    exact Table.paired h.narrow (p := p) (by rwa [form]) (by omega) (eq.symm ▸ hit)
  exact Table.first_wave h.base (p := p) (by decide) (by omega) hit

theorem Dual.eight (h : Dual x y d e b) (hit : i ∈ x.visible j p)
    (early : skyline x y p ≤ 8) : i ∈ y.first j 5 := by
  unfold skyline at early
  have no : x.form p.1 ≠ .wide := fun eq => by have := Table.large eq; omega
  have form : y.form p.1 = x.form p.1 := by simp [Table.form,Table.path,h.same]
  have eq : y.visible j p = x.visible j p := by simp [Table.visible,Table.served,Table.path,h.same]
  exact Table.arrived h.narrow (p := p) (by rwa [form]) (by omega) (eq.symm ▸ hit)

namespace Rates

def row (r : Rates) (x y : Desk) (j : Fin 8) (b : Bool) : Weight 16 :=
  fun i => r.a*missing (x.first j 1) i + r.b*missing (x.first j 2) i +
    r.c*missing (third x y j b) i + r.d*missing (y.first j 5) i

def due (r : Rates) (t : Nat) :=
  (if 5 < t then r.a else 0) + (if 6 < t then r.b else 0) +
  (if 7 < t then r.c else 0) + (if 8 < t then r.d else 0)

def price (r : Rates) (g : Bool) (t : Nat) :=
  if 9 < t ∨ (9 = t ∧ g) then 2*r.due t else r.due t

def lower (r : Rates) (b g : Bool) :=
  let q := if g then 1 else 0
  r.a*(12+q) + r.b*(8+q) + r.c*(if b then 8 else 4+q) + r.d

private theorem step {m : Nat} {xs : List Row} (hi : t ≤ m → i ∈ xs) (a : Nat) :
    a * missing xs i ≤ if m < t then a else 0 := by
  by_cases old : t ≤ m
  · simp [missing,hi old]
  rw [if_pos (by omega)]
  unfold missing; split <;> simp

theorem rate (r : Rates) (h : Dual x y d e b) (hit : i ∈ x.visible j p)
    (early : skyline x y p ≤ t) : r.row x y j b i ≤ r.due t := by
  have low := Nat.le_trans (Nat.le_max_left _ _) early
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (step (fun _ => Table.first_wave h.base (p := p) (by decide) (by omega) hit) _)
    (step (fun _ => Table.first_wave h.base (p := p) (by decide) (by omega) hit) _))
    (step (fun u => h.seven hit (Nat.le_trans early u)) _))
    (step (fun u => h.eight hit (Nat.le_trans early u)) _)

theorem quote (r : Rates) (h : Dual x y d e b) (early : skyline x y p ≤ t) :
    packet (r.row x y j b) (x.visible j) p ≤ r.price (giant x) t := by
  rw [price]
  split
  · exact Table.packet_le (x.counted j p) (fun _ hit => r.rate h hit early)
  next thin =>
    by_cases narrow : x.form p.1 ≠ .wide
    · exact Table.alone_le narrow fun _ hit => r.rate h hit early
    have wide := Classical.byContradiction narrow
    have lt := Table.large wide
    unfold skyline at early
    have cheap : x.reply p ≤ 8 := by omega
    apply Nat.le_trans (Table.packet_le (b := 0) (x.counted j p) _)
    · exact Nat.zero_le _
    intro i hit
    have positive := List.length_pos_of_mem (Table.giant h.base wide cheap hit)
    have size := x.lane_count j
    have ok : giant x := decide_eq_true (by omega)
    exact False.elim (thin (.inr ⟨by omega,ok⟩))

theorem volume (r : Rates) (j : Fin 8) (h : Dual x y d e b) :
    r.lower b (giant x) ≤ total (r.row x y j b) := by
  let q := if giant x then 1 else 0
  have qle : q ≤ x.early.length := by simp [q,giant]; split <;> omega
  have first := h.base.bound j (ticks := 1) (by decide)
  have next := h.base.bound j (ticks := 2) (by decide)
  have latest := h.narrow.bound j (ticks := 5) (by decide)
  have step : (if b then 8 else 4+q) ≤ total (missing (third x y j b)) := by
    apply Nat.le_trans _ (missing_bound _)
    rw [third]
    split
    · have := Table.thin h.narrow j; omega
    have := h.base.bound j (ticks := 3) (by decide)
    omega
  unfold lower row
  rw [add,add,add,scale,scale,scale,scale]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.le_trans (by change 12+q ≤ _; omega) (missing_bound _)))
    (Nat.mul_le_mul_left _ (Nat.le_trans (by change 8+q ≤ _; omega) (missing_bound _))))
    (Nat.mul_le_mul_left _ step))
    (by simpa only [Nat.mul_one] using (Nat.mul_le_mul_left r.d
      (Nat.le_trans (show 1 ≤ 16-(y.first j 5).length by omega) (missing_bound _))))

end Rates
end Accelerando.V3.Anvil.Hedge
