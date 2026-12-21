import Accelerando.ISA.AArch64.Lift

namespace Accelerando.AArch64.Extend
open Stencil (initial returned)
open Tile (Entry)

variable {T : Type}

variable {I : Type}

/-- The cursor, code check and trace view can vary independently. -/
structure Decoder (I : Type) where
  cursor : ISA.Cursor I State
  encode : List I → List Nat
  valid : I → Bool

namespace Decoder
variable (d : Decoder I)

/-- One execution relation for the same encodings, independent of
    the features retained for pricing the trace. -/
def routine (project : List I → T) (img : List I) (code : List Nat) :
    Behavior Entry T :=
  .graph fun s t ops => code = d.encode img ∧ img.all d.valid ∧
    ∃ raw out, d.cursor.Runs img ⟨initial s.regs,s.data⟩ raw out ∧
      t = ⟨returned s.regs out.reg,out.mem⟩ ∧ ops = project raw

theorem realize {project : List I → T}
    {spec : Contract Entry} {img : List I} {path : T} (valid : img.all d.valid)
    (witness : ∀ s, spec.pre s → ∃ raw t,
      d.cursor.Runs img ⟨initial s.regs,s.data⟩ raw t ∧
      project raw = path ∧ spec.post s ⟨returned s.regs t.reg,t.mem⟩) :
    Uniform (d.routine project img (d.encode img)) spec path := by
  apply Uniform.graph
  intro s legal
  obtain ⟨raw,t,run,same,out⟩ := witness s legal
  refine ⟨_,⟨rfl,valid,_,_,run,rfl,same.symm⟩,out,?_⟩
  rintro _ _ ⟨_,_,_,_,other,rfl,rfl⟩
  obtain ⟨rfl,rfl⟩ := run.unique other
  exact ⟨rfl,same.symm⟩

theorem preserves {img ops : List I} {s t : State} (h : d.cursor.Runs img s ops t)
    (valid : ∀ i ∈ img, ∀ a, Stencil.Keeps a.reg (d.cursor.step a i).reg) :
    Stencil.Keeps s.reg t.reg := by
  obtain ⟨_,_,ran,_⟩ := h
  exact ⟨fun j lo => ran.frame (fun a => a.reg.x j) (fun i m a => (valid i m a).x j lo),
    fun j lo hi => ran.frame (fun a => a.reg.v j) (fun i m a => (valid i m a).v j lo hi)⟩

end Decoder

def decoder (r : Region) : Decoder Insn := ⟨cpu r,bytes,Insn.valid⟩

abbrev routine (r : Region) (project : List Insn → T) := (decoder r).routine project

theorem realize {r : Region} {project : List Insn → T}
    {spec : Contract Entry} {img : List Insn} {path : T} (valid : img.all Insn.valid)
    (witness : ∀ s, spec.pre s → ∃ raw t,
      (cpu r).Runs img ⟨initial s.regs,s.data⟩ raw t ∧
      project raw = path ∧ spec.post s ⟨returned s.regs t.reg,t.mem⟩) :
    Uniform (routine r project img (bytes img)) spec path :=
  (decoder r).realize valid witness

theorem linear {r : Region} {s : State} {body : List Insn} (live : body.all straight)
    (safe : (cpu r).Safe s body) :
    (cpu r).Runs (body++[ret]) s (body++[ret]) (body.foldl eval s) := by
  have row : ISA.Cursor.Linear straight (body++[ret]) 0 body :=
    ⟨live,by simp⟩
  refine ⟨_,_,walk row safe,?_,rfl⟩
  simp [cpu]

end Accelerando.AArch64.Extend
