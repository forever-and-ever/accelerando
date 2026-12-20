import Accelerando.Results.Widen.Exit

namespace Accelerando.Widen
open AArch64.Extend AArch64.AAPCS64 V3.Conveyor
open AArch64.Stencil (Reg initial returned)
open AArch64.Tile (Entry base)

def contract (x : Slice) : Contract Entry := abi.protect Call.regs
  ⟨fun s => base s.regs 0 = x.p ∧ base s.regs 1 = x.n ∧ base s.regs 2 = x.d,
    fun s t => t.data = x.render s.data x.n⟩

/-- The slice is the read/write permission of the interpreter.
    The execution itself starts from the caller's registers. -/
def interpret (x : Slice) (img : List Insn) (code : List Nat) : Behavior Entry (List (Op Reg)) :=
  .graph fun s t ops => code = bytes img ∧ img.all Insn.valid ∧
    ∃ raw out, x.bank.Runs img ⟨initial s.regs,s.data⟩ raw out ∧
      t = ⟨returned s.regs out.reg,out.mem⟩ ∧ ops = price raw

abbrev function (x : Slice) := interpret x (image x.mode)

theorem realized (x : Slice) {img : List Insn} (valid : img.all Insn.valid)
    (witness : ∀ s, (contract x).pre s → ∃ raw t,
      x.bank.Runs img ⟨initial s.regs,s.data⟩ raw t ∧
      price raw = path x.turns x.rest ∧ (contract x).post s ⟨returned s.regs t.reg,t.mem⟩) :
    Uniform (interpret x img (bytes img)) (contract x) (path x.turns x.rest) := by
  apply Uniform.graph
  intro s legal
  obtain ⟨raw,t,run,same,out⟩ := witness s legal
  refine ⟨_,⟨rfl,valid,_,_,run,rfl,same.symm⟩,out,?_⟩
  rintro _ _ ⟨_,_,_,_,other,rfl,rfl⟩
  obtain ⟨rfl,rfl⟩ := run.unique other
  exact ⟨rfl,same.symm⟩

theorem correct (x : Slice) :
    Uniform (function x (program x.mode)) (contract x) (path x.turns x.rest) := by
  apply realized x (checked x.mode).1
  intro s legal
  obtain ⟨p,n,d⟩ := legal.2
  obtain ⟨t,run,out⟩ := x.machine s.data ⟨initial s.regs,s.data⟩ p n d rfl
  have frame := restores run (checked x.mode).2.1
  exact ⟨_,_,run,erase ..,frame.restores,out⟩

end Accelerando.Widen
