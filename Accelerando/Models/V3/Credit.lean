import Accelerando.Models.V3.Scalar
import Accelerando.Schedule.Window

namespace Accelerando.V3.Scalar
open Joint Cone

variable {n d cut : Nat} {path : V3.Trace} {issue : Scalar.Plan} {seen : Rows n}

def replies (path : V3.Trace) (seen : Rows n) (j : Fin 8) (t i : Nat) (s : Slot V3.Unit) :=
  if s.start + delay (formAt path i) ≤ t then seen j (i,false) ++ seen j (i,true) else []

def count (path : V3.Trace) (issue : Scalar.Plan) (seen : Rows n) (j : Fin 8) (t : Nat) :=
  collect issue (replies path seen j t)

def tariff : Quote V3.Unit := ⟨.result,1⟩

private theorem billed (f : Form) (start : Nat) (r : Route V3.Unit) (route : r ∈ V3.routes f)
    (fast : delay f < 8) :
    width f false + width f true ≤ tariff.fee ⟨start,r⟩ := by
  have shape : ∀ g : Form, ∀ v ∈ V3.routes g, delay g < 8 →
      width g false + width g true ≤ tariff.fee ⟨0,v⟩ := by
    intro g; cases g <;> decide +kernel
  exact shape f r route fast

theorem capacity (h : (V3.backend .ports).Run path issue d) (ok : Width path seen)
    (j : Fin 8) {t : Nat} (small : t < 8) :
    (count path issue seen j t).length ≤ (t-3)*4 := by
  let prices := (List.range (t-3)).map tariff.stamp
  have bill : cost prices (V3.backend .ports).supply = (t-3)*4 := by
    simp [prices,cost,demand,Function.comp_def,tariff,Quote.stamp,V3.backend,rate,
      List.map_const']
  rw [← bill]
  refine h.legal.collect_le _ _ ?_
  intro i s paid
  obtain ⟨b,node⟩ := h.named paid
  have form : formAt path i = b.form := by simp [formAt,node]
  rw [replies,form]
  split
  · next early =>
    have fast : delay b.form < 8 := by omega
    have four : 4 ≤ delay b.form := by cases b.form <;> decide
    have inc : tariff.stamp (Workload.single.phase (0+s.start)) ∈ prices :=
      List.mem_map_of_mem (List.mem_range.mpr (by simp [Workload.phase]; omega))
    rw [List.length_append]
    have width := Nat.add_le_add (ok j (i,false)) (ok j (i,true))
    simp only [form] at width
    have price := billed b.form s.start _ (h.valid node paid).1 fast
    have fee := tariff.covered _ _ _ inc
    simpa [Slot.delay] using Nat.le_trans (Nat.le_trans width price) fee
  exact Nat.zero_le _

theorem received (h : (V3.backend .ports).Run path issue d) (ok : Width path seen)
    (j : Fin 8) {t : Nat} (p : Port) (early : due path issue p ≤ t) :
    seen j p ⊆ count path issue seen j t := by
  intro row hit
  have nz := Nat.lt_of_lt_of_le (List.length_pos_of_mem hit) (ok j p)
  cases g : path[p.1]? with
  | none => simp [formAt,g,width] at nz
  | some b =>
    obtain ⟨s,slot⟩ := h.scheduled g
    simp only [due,slot,Option.map_some,Option.getD_some] at early
    apply mem_collect (f := replies path seen j t) slot
    rw [replies,if_pos early]
    cases p with
    | mk i b =>
      cases b
      · exact List.mem_append_left _ hit
      exact List.mem_append_right _ hit

def credits (path : V3.Trace) (issue : Scalar.Plan) (seen : Rows n) (j : Fin 8) (t : Nat) :=
  count path issue seen j (t-1) ++ count path issue seen j t

theorem layer (h : (V3.backend .ports).Run path issue d) (ok : Width path seen)
    (j : Fin 8) (small : cut ≤ 6) :
    Layer (due path issue) cut (seen j) (credits path issue seen j cut) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p lt i mem
    have p₁ := List.count_pos_iff.mpr (received h ok j (t := cut-1) p (by omega) mem)
    have p₂ := List.count_pos_iff.mpr (received h ok j p (Nat.le_of_lt lt) mem)
    rw [credits,List.count_append]
    omega
  · exact fun p e _ h' => List.mem_append_right _ (received h ok j p e h')
  · intro p e
    refine Nat.le_trans (ok j p) ?_
    unfold due at e
    generalize formAt path p.1 = f at e ⊢
    cases f <;> cases p.2 <;> simp [delay,width] at e ⊢ <;> omega
  intro k p e
  have le := ok j p
  have max : width (formAt path p.1) p.2 ≤ 2 := by
    cases formAt path p.1 <;> cases p.2 <;> decide
  by_cases z : k = 0
  · subst k
    unfold due at e
    refine Nat.le_trans (Nat.mul_le_mul_left _ le) ?_
    generalize formAt path p.1 = f at e ⊢
    cases f <;> cases p.2 <;> simp [delay,width] at e ⊢ <;> omega
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k+1 by omega)
  omega

theorem thin {t : Trace} {p : Scalar.Plan} (ok : Width t.path seen)
    (legal : Legal physical.supply .single (physical.lower t) p) (valid : permits t p)
    (done : Done p (cut+3)) (lo : 4 ≤ cut) (hi : cut ≤ 6) (size : n = 4*(cut-2)) :
    (account t seen).Fits cut (due t.path (backend t p)) := by
  have h := underlying legal done
  refine ⟨Script.valid valid (elapsed_le.mpr done),?_⟩
  intro j
  refine ⟨_,layer h ok j hi,?_⟩
  rw [credits,List.length_append]
  have a := capacity h ok j (show cut-1 < 8 by omega)
  have b := capacity h ok j (show cut < 8 by omega)
  omega

end Accelerando.V3.Scalar
