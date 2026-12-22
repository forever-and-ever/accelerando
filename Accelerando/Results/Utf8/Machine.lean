import Accelerando.Results.Utf8.Cycle
import Accelerando.Results.Utf8.Preload

namespace Accelerando.Utf8
open X86 X86.Vex X86.SysV

def body (p n : Nat) :=
  prelude p n ++ header p ++ rounds p n 64 ((n-1)/64) ++ ending (p+n-64)

def record (e : Slice.Entry) := opening e ++ body (origin e) (extent e)

def direct (p n : Nat) := code (Text.entry ++ [Text.direct]) ++ body p n

theorem longTrace {e : Slice.Entry} (large : 128 ≤ Slice.size e) :
    record e = direct (Slice.base e) (Slice.size e) := by
  simp [record,direct,opening,origin,extent,large,Nat.max_eq_right large]

def validator := behavior Text.constants Text.program

theorem executes (law : LaneLaw) (e : Slice.Entry) (ok : Legal e) :
    ∃ t, exec Text.constants Text.program e t (record e) ∧
      gpr t.cpu 0 = answer (Slice.base e) (Slice.size e) e.data := by
  obtain ⟨d,s,path,ready,sound,ptr,len⟩ := openPath ok
  obtain ⟨r,hot,start⟩ := Buffer.prime ready
  obtain ⟨u,head,progress⟩ := Buffer.begin law start
  obtain ⟨v,loop,done⟩ := Buffer.cycle law progress
    (q:=(d.n-1)/64) (by have := d.long; omega)
  obtain ⟨t,finish,result⟩ := Buffer.endPath done sound
  have all := path.link (((hot.link head).link loop).link finish)
  have last := all.finish (by change Text.program[112]? = some Op.ret; decide)
  refine ⟨t,?_,result⟩
  unfold record body ending
  rw [← ptr,← len]
  simp only [List.append_assoc] at last ⊢
  exact last

theorem machine (law : LaneLaw) :
    Implements validator (Slice.function answer) ∧
      ∀ {s t tr}, Legal s → validator.returns s t tr → tr = record s := by
  apply ISA.traced (record:=fun s t => t = record s)
  · intro s ok
    obtain ⟨t,run,result⟩ := executes law s ok
    exact ⟨t,_,_,run,rfl,returns (by decide +kernel) run result,rfl⟩
  exact fun a b => ISA.Cursor.Observed.unique a b

end Accelerando.Utf8
