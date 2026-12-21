import Accelerando.Schedule.Subdivide
import Accelerando.Schedule.Debit

namespace Accelerando.Joint.Dilation
open Scoreboard
variable {K R : Type} (g : Dilation R)

def op (f : Instruction K R) : Instruction K R :=
  {f with front:=g.route f.front,execute:=g.route f.execute}

def beat (b : Beat K R) : Beat K R := ⟨g.op b.op,g.stride*b.enter,g.stride*b.issue⟩

def board (s : File K Nat) : File K Nat :=
  ⟨g.stride*s.door,fun k => g.stride*s.atName k⟩

theorem follows (z : Tile K R) : path (z.map g.beat) = (path z).map g.op := by
  simp only [path,List.map_map]; rfl

theorem charges (z : Tile K R) : plan (z.map g.beat) = (plan z).map g.slot := by
  simp [plan,beat,op,slot,Beat.front,Beat.back,List.map_flatMap,List.flatMap_map]

theorem route_ok {r : Route R} (h : clear r) :
    clear (g.route r) ∧ (g.route r).duration ≤ g.stride*r.duration := by
  have big := Nat.le_mul_of_pos_left (r.duration-1) g.pos
  have eq : g.stride*(r.duration-1) + g.stride = g.stride*r.duration := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,show r.duration-1+1=r.duration by have := h.1; omega]
  have min : 0 < g.width r := Nat.zero_lt_succ _
  have max := g.le r
  refine ⟨⟨?_,?_⟩,?_⟩
  · unfold route;dsimp;omega
  · intro y mem
    obtain ⟨x,used,here⟩ := List.mem_flatMap.mp mem
    obtain ⟨i,pos,rfl⟩ := List.mem_map.mp here
    have early : x.tick ≤ r.duration-1 := Nat.le_sub_one_of_lt (h.2 x used)
    have := Nat.mul_le_mul_left g.stride early
    rw [List.mem_range] at pos
    simp only [route]
    split
    · next instant =>
      have z := beq_iff_eq.mp (List.all_eq_true.mp instant x used)
      rw [z,Nat.mul_zero];omega
    omega
  simp only [route]
  split <;> omega

theorem finish {s : Slot R} (h : clear s.route) :
    (g.slot s).finish ≤ g.stride*s.finish := by
  rw [Slot.finish,Slot.finish,Nat.mul_add]
  exact Nat.add_le_add_left (g.route_ok h).2 _

variable [DecidableEq K] {s t : File K Nat} {z : Tile K R}

/-- Stretched times are upper bounds on register readiness.
    Single-beat controls need not grow slower with the data path. -/
theorem run (ok : Run s t z) : Run (g.board s) (g.board t) (z.map g.beat) := by
  induction z generalizing s with
  | nil =>
    exact ⟨Nat.mul_le_mul_left _ ok.1,fun i => Nat.mul_le_mul_left _ (ok.2 i)⟩
  | cons b z ih =>
    obtain ⟨⟨a,c,d,e,f⟩,rest⟩ := ok
    refine ⟨⟨(g.route_ok a).1,(g.route_ok c).1,Nat.mul_le_mul_left _ d,Nat.mul_le_mul_left _ e,
      fun i hi => Nat.mul_le_mul_left _ (f i hi)⟩,(ih rest).weaken ?_⟩
    refine ⟨Nat.le_refl _,?_⟩
    intro i
    by_cases hit : i ∈ b.op.targets <;> simp only [File.next,board,beat,op,hit,if_true,if_false]
    · exact g.finish (s:=b.back) c
    exact Nat.le_refl _

variable [DecidableEq R] {p : Nat} {old new : Supply R}

/-- The same transformation works for arbitrarily long traces and
    different front-end and execution prices. No re-scheduling. -/
theorem periodic {ops : List (Instruction K R)} (eq : path z = ops)
    (order : Run (empty 0) t z)
    (fits : Repeats old (jobs ops) p [plan z])
    (enough : ∀ u i, old u (i/g.stride) ≤ new u i) :
    Repeats new (jobs (ops.map g.op)) (g.stride*p) [plan (z.map g.beat)] := by
  have play := g.run order
  rw [show g.board (empty (K:=K) 0) = empty 0 by simp [board,empty]] at play
  refine ⟨Nat.mul_pos g.pos fits.positive,Nat.zero_lt_succ _,?_,?_⟩
  · intro x mem
    obtain rfl := List.mem_singleton.mp mem
    refine ⟨by decide,?_,?_⟩
    · rw [← eq,← follows]
      exact play.placed
    rw [charges]
    exact g.capacity (fits.copies _ List.mem_cons_self).resources enough
  simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,charges,scale] using
    g.capacity fits.pooled enough

omit [DecidableEq K] in
/-- If the bottleneck expands for the full block, it stays a
    bottleneck. A dispatch-only, control or otherwise uncharged
    route can use a smaller block. -/
theorem conserved (u : R) (full : ∀ r : Route R,
    0 < meter u ⟨0,r⟩ → g.width r = g.stride) (code : List (Instruction K R)) :
    demand (fee u) (code.map g.op) = g.stride*demand (fee u) code := by
  have one (i : Instruction K R) : fee u (g.op i) = g.stride*fee u i := by
    rw [fee,fee,Nat.mul_add,← g.scaled u full,← g.scaled u full]
    rfl
  induction code with
  | nil => simp [demand]
  | cons i code ih =>
    simp only [demand,List.map_cons,List.sum_cons,one] at ih ⊢
    rw [ih,Nat.mul_add]

end Accelerando.Joint.Dilation
