import Accelerando.Results.Crucible.Machine
import Accelerando.Models.V3.Crucible

namespace Accelerando.Crucible
open Widen (Slice Mode contract canonical)
open AArch64.Extend
open AArch64.Stencil (Reg initial returned)
open AArch64.Tile (Entry)
open V3.Conveyor

def tag (i : Insn) : List (Stamped Reg) :=
  i.ops.map fun op => ⟨op,match i with | .pair .. => true | _ => false,0⟩

def enrich (xs : List Insn) := xs.flatMap tag

def through (g t : Nat) := enrich (trace canonical g t)

theorem universal (m : Mode) (g t : Nat) : enrich (trace m g t) = through g t := by
  have stripEq (j : Nat) : enrich (strip m j) = enrich (strip canonical j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      unfold enrich at *
      rw [strip,strip,List.flatMap_append,List.flatMap_append,ih];rfl
  have body : enrich (lap m g) = enrich (lap canonical g) := by
    specialize stripEq g
    unfold enrich at *
    simp only [lap,frame,List.flatMap_append,stripEq]
    rfl
  have full : enrich (List.replicate t (lap m g)).flatten =
      enrich (List.replicate t (lap canonical g)).flatten := by
    induction t with
    | zero => rfl
    | succ j ih =>
      unfold enrich at *
      simp only [List.replicate_succ,List.flatten_cons,List.flatMap_append,ih,body]
  unfold through enrich
  unfold enrich at full
  simp only [trace,List.flatMap_append,full]
  rfl

/-- Bind the processor, full instruction path, ABI and meter before
    choosing the tariff or quota history. -/
def native (x : Slice) (xs : List Insn) (code : List Nat) : Behavior Entry (List (Stamped Reg)) :=
  .graph fun s t ops => code = bytes xs ∧ xs.all Insn.valid ∧
    ∃ raw out, x.bank.Runs xs ⟨initial s.regs,s.data⟩ raw out ∧
      t = ⟨returned s.regs out.reg,out.mem⟩ ∧ ops = enrich raw

def execute (x : Slice) (g : Nat) := native x (image x.mode g)

theorem correct {x : Slice} {g t : Nat} (h : Fit x g t) :
    Uniform (execute x g (program x.mode g)) (contract x) (through g t) := by
  apply Uniform.graph
  intro s legal
  obtain ⟨u,z,out⟩ := machine x h s legal
  refine ⟨_,⟨rfl,(sound _ g h.range).1,_,_,z,rfl,(universal ..).symm⟩,out,?_⟩
  rintro _ _ ⟨_,_,_,_,other,rfl,rfl⟩
  obtain ⟨rfl,rfl⟩ := z.unique other
  exact ⟨rfl,(universal ..).symm⟩

end Accelerando.Crucible
