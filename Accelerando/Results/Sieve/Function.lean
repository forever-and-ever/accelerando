import Accelerando.ISA.AArch64.Frame
import Accelerando.Results.Sieve.Exit

namespace Accelerando.Sieve
open AArch64.Stencil AArch64.AAPCS64 V3.Conveyor
open AArch64 (Memory)
open AArch64.Tile (Entry base)

def value (t : Entry) := (t.regs.x 0).toNat % 2^32

def contract (q : Slice) : Contract Entry := abi.protect Call.regs
  ⟨fun s => base s.regs 0 = q.p ∧ base s.regs 1 = q.n,
    fun s t => t.data = s.data ∧ value t = (Scan.ascii q.p q.n s.data).toNat⟩

def path (q : Slice) := (trace q.turns q.rest).map Insn.op

/-- A partial interpreter for one linked image. Path checks every
    fetch, conditional branch, active range and sector boundary.
    An unavailable or ambiguous execution fails. -/
def function (code : List Nat) : Behavior Entry (List (Op Reg)) :=
  .graph fun s t ops => code = bytes image ∧ image.all Insn.valid ∧
    ∃ raw out, Runs image s.data (base s.regs 0) (base s.regs 1) (initial s.regs) raw out ∧
      t = ⟨returned s.regs out,s.data⟩ ∧ ops = raw.map Insn.op

theorem machine (q : Slice) (s : File) (m : Memory) (base : s.num 0 = q.p) (size : s.num 1 = q.n) :
    ∃ t, Runs image m q.p q.n s (trace q.turns q.rest) t ∧ t.x 0 = answer m q.p q.n := by
  obtain ⟨head,start⟩ := beginScan q m s base size
  have k : q.turns - 1 + 1 = q.turns := by have := q.full; omega
  have cur := start.cursor
  have ptr : q.cursor = q.p + q.head + 96 := rfl
  have last : q.cursor + 192*q.turns + 16*q.rest + q.last = q.p + q.n := q.extent
  have align : q.head = 16 - q.p%16 := rfl
  obtain ⟨v,main,x,y,facts⟩ := loop m q.p q.n q.tail q.residue.1 q.valid
    (q.turns-1) _ start.count (by omega) (by omega) (by omega)
  rw [k] at main
  rw [cur,k] at y
  rw [start.signs,cur,k] at facts
  obtain ⟨t,finish,result⟩ := close q v m x y facts
  refine ⟨t,⟨_,_,(head.thenDo main).thenDo finish,show image[105]? = some .ret by decide +kernel,?_⟩,result⟩
  simp only [trace,Sieve.ending,fringe,keep,List.append_assoc]
  rfl

theorem correct (q : Slice) : Uniform (function program) (contract q) (path q) := by
  apply Uniform.graph
  intro s legal
  obtain ⟨p,n⟩ := legal.2
  obtain ⟨t,run,answerAt⟩ := machine q (initial s.regs) s.data p n
  have frame := run.restores (by decide +kernel)
  rw [← p,← n] at run
  refine ⟨⟨returned s.regs t,s.data⟩,⟨rfl,wellFormed.1,_,_,run,rfl,rfl⟩,⟨frame,rfl,?_⟩,?_⟩
  · change (t.x 0).toNat % 2^32 = _
    rw [answerAt,answer]
    cases Scan.ascii q.p q.n s.data <;> rfl
  rintro _ _ ⟨_,_,_,_,ran,rfl,rfl⟩
  obtain ⟨rfl,rfl⟩ := run.unique ran
  exact ⟨rfl,rfl⟩

end Accelerando.Sieve
