import Accelerando.Results.Utf8.Jaws
import Accelerando.Results.Utf8.Certificate

namespace Accelerando.Utf8.Guard
open ISA Scan X86 X86.Vex X86.SysV

def run (e : Slice.Entry) (t : Vex.State) (tr : List Event) :=
  Trip e base (enter e) tr t

def validator := ISA.decode run leave some

def Hot (e : Slice.Entry) (n : Nat) :=
  Slice.size e = 512*(n+1) ∧ Seven e.data (Slice.base e) (Slice.size e)

def route (e : Slice.Entry) (tr : List Event) :=
  ∀ n, Hot e n → tr = record (Slice.base e) n

set_option maxRecDepth 8192

theorem history {image : List Op} {dst : Nat} (e : Slice.Entry) (ok : Legal e)
    (law : LaneLaw) (link : Entry e image dst) :
    ∃ t tr, (cursor e Text.constants).From observe image base (enter e) tr t ∧
      gpr t.cpu 0 = answer (Slice.base e) (Slice.size e) e.data ∧
      (512 ≤ Slice.size e → ∃ tail, tr = code entry ++ tail ∧
        March e image dst (Slice.base e) (Slice.size e) tail) := by
  let u := step Text.constants (enter e) (.cmpImm 6 512)
  have ready : Rest e u (Slice.base e) (Slice.size e) :=
    ⟨rfl,rfl,rfl,rfl,rfl,Nat.le_refl _,Nat.le_refl _⟩
  have start : Leg e base (enter e) (code [.cmpImm 6 512]) 114 u :=
    Cursor.Track.one (c:=cursor e Text.constants) (i:=.cmpImm 6 512) (s:=enter e)
      (observe:=Vex.observe) (pc:=base) (by decide +kernel) (by simp [cursor]) trivial
  have init : Leg e base (enter e) (code entry) (if Slice.size e < 512 then 146 else 115) u := by
    refine start.link (branchAt (pc:=114) (cc:=.below) (dst:=146) (wide:=true)
      (by decide +kernel) rfl ?_)
    change (if decide (Slice.size e < 512) then 146 else 115) = _
    simp
  have head := link.copy init (by decide +kernel)
  split at head
  · obtain ⟨t,tr,ran,result⟩ := ready.small law ok
    exact ⟨t,_,head.transfer (link.suffix (by decide) ran),result,fun _ => by omega⟩
  obtain ⟨t,tr,ran,result,log⟩ := loop link ok ready (by omega)
  refine ⟨t,_,head.transfer ran,result,?_⟩
  exact fun _ => ⟨tr,rfl,log⟩

theorem via {image : List Op} {dst : Nat} (e : Slice.Entry) (ok : Legal e)
    (law : LaneLaw) (link : Entry e image dst) :
    ∃ t tr, (cursor e Text.constants).From observe image base (enter e) tr t ∧
      gpr t.cpu 0 = answer (Slice.base e) (Slice.size e) e.data ∧
      ∀ n, Hot e n → tr = code entry ++ marchTo dst (Slice.base e) n := by
  obtain ⟨t,tr,go,answer,path⟩ := history e ok law link
  refine ⟨t,tr,go,answer,?_⟩
  intro n h
  obtain ⟨_,rfl,walk⟩ := path (by have := h.1; omega)
  rw [walk.plain n h.1 h.2]

theorem executes (law : LaneLaw) (e : Slice.Entry) (ok : Legal e) :
    ∃ t tr, run e t tr ∧ gpr t.cpu 0 = answer (Slice.base e) (Slice.size e) e.data ∧
      route e tr :=
  via (image:=program) (dst:=0) e ok law
    ⟨by decide +kernel,fun _ _ _ h => h,fun _ h => h,fun h => h.handoff law ok⟩

/-- The path condition restricts the hot schedule only. Correctness
    includes every short, multilingual and malformed slice. -/
theorem machine (proof : mismatch.Closed) :
    Implements validator (Slice.function answer) ∧
      ∀ {e t tr}, Legal e → validator.returns e t tr → route e tr := by
  apply ISA.traced (record:=route)
  · intro e ok
    obtain ⟨t,tr,ran,answer,log⟩ := executes (laneOfUnsat proof) e ok
    exact ⟨t,tr,tr,ran,rfl,returnsAt (by decide +kernel) ran answer,log⟩
  exact fun a b => Cursor.From.unique a b

theorem correct : Implements validator (Slice.function answer) := (machine mismatch.unsat).1

end Accelerando.Utf8.Guard
