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
def function (x : Slice) (code : List Nat) : Behavior Entry (List (Op Reg)) :=
  .graph fun s t ops => code = program x.mode ∧ (image x.mode).all Insn.valid ∧
    ∃ raw out, x.bank.Runs (image x.mode) ⟨initial s.regs,s.data⟩ raw out ∧
      t = ⟨returned s.regs out.reg,out.mem⟩ ∧ ops = price raw

theorem correct (x : Slice) :
    Uniform (function x (program x.mode)) (contract x) (path x.turns x.rest) := by
  apply Uniform.graph
  intro s legal
  obtain ⟨p,n,d⟩ := legal.2
  obtain ⟨t,run,out⟩ := x.machine s.data ⟨initial s.regs,s.data⟩ p n d rfl
  have valid := checked x.mode
  have frame := restores run valid.2.1
  refine ⟨⟨returned s.regs t.reg,t.mem⟩,⟨rfl,valid.1,_,_,run,rfl,(erase ..).symm⟩,
    ⟨frame.restores,out⟩,?_⟩
  rintro _ _ ⟨_,_,_,_,other,rfl,rfl⟩
  obtain ⟨rfl,rfl⟩ := run.unique other
  exact ⟨rfl,(erase ..).symm⟩

end Accelerando.Widen
