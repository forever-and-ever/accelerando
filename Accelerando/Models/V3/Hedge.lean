import Accelerando.Models.V3.Margin

namespace Accelerando.V3.Anvil
open Mass Spur
namespace Hedge

abbrev Desk := Table 16
abbrev Row := Fin 16

def skyline (x y : Desk) (p : Scalar.Port) := max (x.reply p+1) (y.reply p)

def trim (x : Desk) (j : Fin 8) : Weight 16 :=
  fun i => if i ∈ x.lanes j then min (x.ladder j 1 128 i) 224 else x.ladder j 1 128 i

def bump (x : Desk) (j : Fin 8) (r : Row) : Weight 16 :=
  fun i => x.ladder j 1 128 i + if i = r then 192 else 0

variable {x y : Desk} {j : Fin 8} {d e : Nat}

theorem gross (h : Issued x d 4) (j : Fin 8) :
    1920 + 224 * x.early.length ≤ total (x.ladder j 1 128) := by
  have := Table.volume h j 1 128
  have cap := h.bound j (ticks := 1) (by decide)
  omega

private theorem trimmed (h : Issued x d 4) (j : Fin 8) (q : x.early.length ≠ 0 ∨ 2048 < total (x.ladder j 1 128)) :
    2048 < total (trim x j) := by
  have sub : total (x.ladder j 1 128) ≤ total (trim x j) +
      bill (fun _ => 32) (· ∈ x.lanes j) := by
    rw [bill,← add]
    apply mono
    intro i
    have := x.ceiling j 1 128 i
    by_cases hit : i ∈ x.lanes j
    · simp only [trim,hit,if_true]; omega
    simp [trim,hit]
  have cap : bill (n := 16) (fun _ => 32) (· ∈ x.lanes j) ≤ (x.lanes j).length * 32 :=
    list_bound _ (fun _ m => m) fun _ _ => Nat.le_refl _
  have := x.lane_count j
  have weight := gross h j
  have eq : x.early.length = 0 → (x.lanes j).length = 0 := by omega
  omega

private theorem bonus_weight (x : Desk) (j : Fin 8) (r : Row) :
    total (bump x j r) = total (x.ladder j 1 128) + 192 := by
    unfold bump
    rw [add]
    congr 1
    refine Eq.trans ?_ (single (fun _ : Row => 192) r)
    unfold bill
    apply congrArg total
    funext i
    by_cases vis : i = r <;> simp [vis]

private theorem bumped (h : Issued x d 4) (j : Fin 8) (r : Row) :
    2048 < total (bump x j r) := by
  rw [bonus_weight]
  have := gross h j
  omega

theorem floor (x y : Desk) (p) : 5 ≤ skyline x y p :=
  Nat.le_trans (Nat.succ_le_succ (x.minimum _)) (Nat.le_max_left _ _)

theorem before (h : Issued x d 4) (p) (soon : skyline x y p < 9) :
    x.form p.1 ≠ .wide ∧
    ∀ i ∈ x.visible j p, x.ladder j 1 128 i ≤ 2^(skyline x y p) := by
  unfold skyline at soon ⊢
  refine ⟨fun wide => by have := Table.large wide; omega,fun _ hit => ?_⟩
  exact Nat.le_trans (Table.price (t := 1) h hit (by decide))
    (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))

theorem funded (h : Issued x d 4) (j : Fin 8) (y : Desk) :
    Margin 5 (skyline x y) (x.visible j) (trim x j) := by
  have cut (i) : trim x j i ≤ x.ladder j 1 128 i := by
    unfold trim; split <;> omega
  have cap (i) : trim x j i ≤ 256 := Nat.le_trans (cut i) (x.ceiling j 1 128 i)
  have limit := mono (b := fun _ => 256) cap
  rw [const] at limit
  refine payable (floor x y) limit ?_ ?_ ?_
  · intro p soon
    obtain ⟨narrow,limit⟩ := before (j := j) h p soon
    exact Table.alone_le narrow fun i hit => Nat.le_trans (cut i) (limit _ hit)
  · intro p start
    by_cases wide : x.form p.1 = .wide
    · apply Table.packet_le (b := 224) (x.counted j p)
      intro i mem
      have early : x.reply p ≤ 8 := by unfold skyline at start; omega
      rw [trim,if_pos (Table.giant h wide early mem)]
      exact Nat.min_le_right _ _
    exact Table.alone_le wide fun i _ => Nat.le_trans (cap i) (by decide)
  intro p
  exact Nat.le_trans (Table.packet_le (x.counted _ _) (fun i _ => cap i)) (by decide)

private theorem omitted (h : Issued y e 3) (same : x.events = y.events) (j : Fin 8) :
    ∃ r : Row, ∀ p, r ∈ x.visible j p → 9 ≤ skyline x y p := by
  obtain ⟨r,miss⟩ : ∃ r : Row, r ∉ y.first j 5 := by
    apply Classical.byContradiction
    intro no
    have cover : List.finRange 16 ⊆ y.first j 5 :=
      fun i _ => Classical.byContradiction fun absent => no ⟨i,absent⟩
    have count := (List.nodup_finRange _).length_le_of_subset cover
    rw [List.length_finRange] at count
    have := h.bound j (ticks := 5) (by decide)
    omega
  refine ⟨r,fun p hit => Nat.le_of_not_gt fun early => miss ?_⟩
  unfold skyline at early
  have scalar : x.form p.1 ≠ .wide := fun w => by have := Table.large w; omega
  have form : y.form p.1 = x.form p.1 := by simp [Table.form,Table.path,same]
  have eq : y.visible j p = x.visible j p := by simp [Table.visible,Table.served,Table.path,same]
  exact Table.arrived h (p := p) (by rwa [form]) (by omega) (eq.symm ▸ hit)

private theorem two_rows (x : Desk) (j : Fin 8) (r : Row) (p) :
    packet (bump x j r) (x.visible j) p ≤ 704 := by
  let extra : Weight 16 := fun _ => 192
  have pair : packet (x.ladder j 1 128) (x.visible j) p ≤ 2 * 256 :=
    Table.packet_le (x.counted _ _) fun i _ => x.ceiling _ _ _ i
  refine Nat.le_trans ?_ (Nat.add_le_add pair (Nat.le_of_eq (single extra r)))
  unfold packet bill
  rw [← add]
  apply mono
  intro i
  by_cases hit : i = r <;> simp [bump,hit,extra] <;> split <;> omega

private theorem bonus (h : Issued x d 4) (no : x.early.length = 0)
    (thin : total (x.ladder j 1 128) ≤ 2048) {r : Row}
    (miss : ∀ p, r ∈ x.visible j p → 9 ≤ skyline x y p) :
    Margin 5 (skyline x y) (x.visible j) (bump x j r) := by
  have cap (i) : bump x j r i ≤ 448 := by
    have := x.ceiling j 1 128 i
    unfold bump; split <;> omega
  refine payable (floor x y) (by rw [bonus_weight]; omega) ?_ ?_
    (fun p => Nat.le_trans (two_rows _ _ _ p) (by decide))
  · intro p soon
    obtain ⟨narrow,limit⟩ := before (j := j) h p soon
    apply Table.alone_le narrow
    intro i hit
    have ne : i ≠ r := fun eq => Nat.not_le_of_gt soon (miss p (eq ▸ hit))
    rw [bump,if_neg ne,Nat.add_zero]
    exact limit _ hit
  intro p start
  by_cases wide : x.form p.1 = .wide
  · have early : x.reply p ≤ 8 := by unfold skyline at start; omega
    have absent : x.lanes j = [] := by simp [Table.lanes,List.length_eq_zero_iff.mp no]
    apply Table.packet_le (b := 224) (x.counted j p)
    intro i hit
    have := Table.giant h wide early hit
    exact False.elim (List.not_mem_nil (absent ▸ this))
  exact Table.alone_le wide fun i _ => cap i

/-- One charge sheet per column, shared by both schedules. -/
theorem incompatible (h : Issued x d 4) (other : Issued y e 3)
    (same : x.events = y.events) (j) :
    ∃ w, Margin 5 (skyline x y) (x.visible j) w ∧ 2^11 < total w := by
  by_cases paid : x.early.length ≠ 0 ∨ 2048 < total (x.ladder j 1 128)
  · exact ⟨_,funded h j y,trimmed h j paid⟩
  obtain ⟨r,late⟩ := omitted other same j
  exact ⟨_,bonus h (by omega) (by omega) late,bumped h j r⟩

end Hedge
end Accelerando.V3.Anvil
