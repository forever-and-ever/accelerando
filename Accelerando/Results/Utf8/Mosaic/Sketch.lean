import Accelerando.Models.Zen2.Span
import Accelerando.Results.Utf8.Mosaic.Tiles

namespace Accelerando.Utf8.Mosaic
open Joint Joint.Scoreboard X86 X86.Vex Zen2 Zen2.Weir

set_option maxRecDepth 8192
set_option maxHeartbeats 550000

def Mask (w : Bool) (xs : List Event) := canopy w (xs.map Event.op)

theorem groupMap (a d : Nat) (ops : List Op) : (group a d ops).map Event.op = ops := by
  simp [group,List.map_map,Function.comp_def]

theorem codeMap (ops : List Op) : (code ops).map Event.op = ops := by
  simp [code,List.map_map,Function.comp_def]

theorem braid (a : Nat) : Braid.row a Guard.probe = group a 0 Guard.probe := by rfl

abbrev Below (b : Nat) (tr : List Event) (xs : Script) :=
  Along Instruction.Shrink (Station.core (tape b tr)) xs

variable {b k p n q lo hi ticks : Nat} {tr ys : List Event} {xs : Script} {wide : Bool}

theorem maskAll (x : List Event) : Below b x (Mask true x) := roof _ _ (by simp)

theorem reserveCost (c : Cost xs ticks) (ok : Below b tr xs) : Cost (Station.core (tape b tr)) ticks :=
  c.shrink ok

theorem append {zs} (l : Below b tr xs) (r : Below b ys zs) : Below b (tr++ys) (xs++zs) := by
  rw [Below,Hot.splice]
  exact l.append r

theorem paidCode {ops : List Op} (ok : Cost (canopy true ops) ticks) :
    Cost (Station.core (tape b (code ops))) ticks := by
  apply reserveCost ok
  simpa only [Mask,codeMap] using maskAll (b:=b) (code ops)

theorem join {j} (l : Cost (Station.core (tape b tr)) ticks)
    (r : Cost (Station.core (tape b ys)) j) :
    Cost (Station.core (tape b (tr++ys))) (ticks+j) := by
  rw [Hot.splice]
  exact l.append r

theorem dry (ops : List Op) : Scope lo hi (code ops) := by
  simp [Scope,code]

private def inside (pre post : Nat) : Op → Bool
  | .memory _ _ _ a | .load _ a =>
    decide ((-a.disp).toNat ≤ pre ∧ a.disp.toNat+32 ≤ post+(-a.disp).toNat)
  | _ => true

theorem strip {a d pre post : Nat} (ops : List Op)
    (bound : ops.all (inside pre post)) (full : 32 ≤ a+post := by omega) :
    Scope (a-pre) (a+post) (group a d ops) := by
  intro e h addr touched
  obtain ⟨op,m,rfl⟩ := List.mem_map.mp h
  have := List.all_eq_true.mp bound _ m
  cases op <;> simp [inside] at this touched <;> omega

private def grid : Op → Bool
  | .memory _ _ _ a | .load _ a =>
    decide (a.disp.toNat%32 = 0 ∧ (-a.disp).toNat = 0)
  | _ => true

private def Permits (wide : Bool) (x : List Event) :=
  ∀ e ∈ x, splitAt e.touch → wide

private theorem Permits.join (l : Permits wide tr) (r : Permits wide ys) :
    Permits wide (tr++ys) :=
  fun e h => (List.mem_append.mp h).elim (l e) (r e)

private theorem cleanCode (ops : List Op) : Permits wide (code ops) := by
  simp [Permits,code,splitAt]

def Fit (wide : Bool) (p : Nat) := p%32 = 0 ∨ wide = true

private theorem solid (fit : Fit wide p) (ops : List Op) (bound : ops.all grid) :
    Permits wide (group p 0 ops) := by
  intro e h split
  rcases fit with pos|yes
  · obtain ⟨op,m,rfl⟩ := List.mem_map.mp h
    have := List.all_eq_true.mp bound _ m
    cases op <;> simp [grid,splitAt] at this split <;> omega
  exact yes

def clearCost (wide : Bool) := if wide then 8 else 4

theorem guardCycle (wide : Bool) :
    Cycle (Mask wide (span 0)) (2*clearCost wide) (if wide then 13 else 11) := by
  cases wide
  · exact Price.spanNPaid
  exact Price.spanWPaid

theorem probeCycle (wide : Bool) :
    Cycle (Mask wide (pass 64)) (clearCost wide) (if wide then 14 else 12) := by
  cases wide
  · exact Price.coastNPaid
  exact Price.coastWPaid

theorem spanScope (p : Nat) : Scope p (p+512) (span p) := by
  rw [span,Guard.blockTo,Guard.checked,braid]
  exact (((strip (pre:=0) _ (by decide)).join (dry _)).join (dry _)).join (dry _)

theorem spanBill (fit : Fit wide p) : Below b (span p) (Mask wide (span 0)) := by
  have matchOps : (span 0).map Event.op = (span p).map Event.op := by
    simp only [span,Guard.blockTo,Guard.checked,braid,List.map_append,groupMap]
  rw [Mask,matchOps]
  apply roof
  rw [span,Guard.blockTo,Guard.checked,braid]
  exact (((solid fit _ (by decide)).join (cleanCode _)).join (cleanCode _)).join (cleanCode _)

theorem passScope (p : Nat) : Scope p (p+256) (pass p) :=
  (((dry _).join (strip (pre:=0) _ (by decide))).join (dry _)).join
    ((strip (pre:=0) _ (by decide)).join (dry _)) |>.join (dry _)

theorem passBill (fit : Fit wide p) : Below b (pass p) (Mask wide (pass 64)) := by
  have matchOps : (pass 64).map Event.op = (pass p).map Event.op := by
    simp only [pass,first,second,List.map_append,groupMap]
  rw [Mask,matchOps]
  apply roof
  rw [pass,first,second]
  exact ((((cleanCode _).join (solid fit _ (by decide))).join (cleanCode _)).join
    ((solid fit _ (by decide)).join (cleanCode _))).join (cleanCode _)

end Accelerando.Utf8.Mosaic
