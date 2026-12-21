import Accelerando.ISA.AArch64.Lift

namespace Accelerando.AArch64.Extend
open Stencil (initial returned)
open Tile (Entry)

variable {T : Type}

/-- One execution relation for the same encodings, independent of
    the features retained for pricing the trace. -/
def routine (r : Region) (project : List Insn → T) (img : List Insn) (code : List Nat) :
    Behavior Entry T :=
  .graph fun s t ops => code = bytes img ∧ img.all Insn.valid ∧
    ∃ raw out, (cpu r).Runs img ⟨initial s.regs,s.data⟩ raw out ∧
      t = ⟨returned s.regs out.reg,out.mem⟩ ∧ ops = project raw

theorem realize {r : Region} {project : List Insn → T}
    {spec : Contract Entry} {img : List Insn} {path : T} (valid : img.all Insn.valid)
    (witness : ∀ s, spec.pre s → ∃ raw t,
      (cpu r).Runs img ⟨initial s.regs,s.data⟩ raw t ∧
      project raw = path ∧ spec.post s ⟨returned s.regs t.reg,t.mem⟩) :
    Uniform (routine r project img (bytes img)) spec path := by
  apply Uniform.graph
  intro s legal
  obtain ⟨raw,t,run,same,out⟩ := witness s legal
  refine ⟨_,⟨rfl,valid,_,_,run,rfl,same.symm⟩,out,?_⟩
  rintro _ _ ⟨_,_,_,_,other,rfl,rfl⟩
  obtain ⟨rfl,rfl⟩ := run.unique other
  exact ⟨rfl,same.symm⟩

theorem linear {r : Region} {s : State} {body : List Insn} (live : body.all straight)
    (safe : (cpu r).Safe s body) :
    (cpu r).Runs (body++[ret]) s (body++[ret]) (body.foldl eval s) := by
  have row : ISA.Cursor.Linear straight (body++[ret]) 0 body :=
    ⟨live,by simp⟩
  refine ⟨_,_,walk row safe,?_,rfl⟩
  simp [cpu]

end Accelerando.AArch64.Extend
