import Accelerando.Results.Utf8.Brake.Machine
import Accelerando.Results.Utf8.Hot
import Accelerando.ISA.X86.Island

namespace Accelerando.Utf8.Switch
open ISA X86 X86.Vex X86.SysV

set_option maxRecDepth 32768

variable (z : Pitch)

def program := (Brake.program z).set 134 (.branch .above Dual.base true)

def bytes := Text.constants.flatMap (fun v => (List.range 32).map fun i => (v i).toNat) ++
  assemble Text.constants.length (program z)

set_option maxHeartbeats 15000000 in
theorem linked :
    encodable Text.constants.length (program z) = true ∧
    offset Text.constants.length (program z) Guard.base = 790 ∧
    offset Text.constants.length (program z) Dual.base = 1362 ∧
    (bytes z).take 790 = Text.bytes ∧ (bytes z).length = 2008+14*z.lead := by
  cases z <;> decide +kernel

private def keep (pc : Nat) := decide (pc < 113 ∨ 143 ≤ pc)

theorem closed (e : Slice.Entry) :
    Cursor.Enclave (cursor e Text.constants) (Brake.program z) (program z) keep := by
  refine island e ?_ (by cases z <;> decide +kernel)
  intro pc i inside found
  simp [keep] at inside
  rw [program,List.getElem?_set_ne (by omega)]
  exact found

def enterAt (pc : Nat) (e : Slice.Entry) (t : Vex.State) (tr : List Event) :=
  (cursor e Text.constants).From observe (program z) pc (enter e) tr t

theorem brakeSame : enterAt z Dual.base = Brake.run z := by
  funext e t tr
  exact propext ((closed z e).equal (by simp [program]) (by decide +kernel)).symm

theorem raw (law : LaneLaw) :
    Implements (ISA.decode (enterAt z 0) leave some) (Slice.function answer) ∧
      ∀ {s t tr}, Legal s → (ISA.decode (enterAt z 0) leave some).returns s t tr → tr = record s := by
  apply ISA.traced (record:=fun e tr => tr = record e)
  · intro e ok
    obtain ⟨t,ran,num⟩ := executes law e ok
    have go := (closed z e).run (pc:=0) (by decide)
      (((Cursor.Observed.fromZero ran).extend Guard.body).extend (Brake.body z))
    exact ⟨t,_,_,go,rfl,returnsAt (by cases z <;> decide +kernel) go num,rfl⟩
  exact fun a b => Cursor.From.unique a b

theorem land {e : Slice.Entry} (law : LaneLaw) (ok : Legal e) :
    Guard.Entry e (program z) Dual.base := by
  refine ⟨by cases z <;> decide +kernel,?_,?_,?_⟩
  · intro pc i skip fetch
    have diff : 134 ≠ pc := by
      rintro rfl
      exact skip (Option.some.inj (fetch.symm.trans
        (show Guard.program[134]? = some Guard.escape by decide +kernel)))
    rw [program,List.getElem?_set_ne (by omega)]
    exact Cursor.firstFetch fetch
  · intro pc s tr t high ran
    exact (closed z e).run (pc:=pc) (by simp [keep]; omega) (ran.extend (Brake.body z))
  intro s p n r
  have space : Within (Vex.handoff e s) e := by
    refine ⟨r.stack,rfl,?_⟩
    change Input e (gpr s.cpu 7) (gpr s.cpu 6)
    rw [r.ptr,r.count]
    exact r.inside
  obtain ⟨t,tr,ran,num,_⟩ := Brake.execute z law _ (space.legal ok rfl)
  have go := tailCompare (p:=Brake.program z) (pc:=Dual.base) (d:=6) (n:=32768)
    space r.pred (by cases z <;> decide +kernel) ran
  refine ⟨_,_,(closed z e).run (pc:=Dual.base) (by decide) go,?_⟩
  change gpr t.cpu 0 = answer (gpr s.cpu 7) (gpr s.cpu 6) s.mem at num
  rw [r.ptr,r.count,r.same] at num
  exact num

def validator := ISA.decode (enterAt z Guard.base) leave some

def route (e : Slice.Entry) (tr : List Event) :=
  ∀ n, Guard.Hot e n → tr = code Guard.entry ++ Guard.marchTo Dual.base (Slice.base e) n

theorem machine (proof : mismatch.Closed) :
    Implements (validator z) (Slice.function answer) ∧
      ∀ {e t tr}, Legal e → (validator z).returns e t tr → route e tr := by
  apply ISA.traced (record:=route)
  · intro e ok
    have law := laneOfUnsat proof
    obtain ⟨t,tr,ran,num,log⟩ := Guard.via e ok law (land z law ok)
    exact ⟨t,tr,tr,ran,rfl,returnsAt (by cases z <;> decide +kernel) ran num,log⟩
  exact fun a b => Cursor.From.unique a b

theorem correct : Implements (validator z) (Slice.function answer) := (machine z mismatch.unsat).1

theorem charge (proof : mismatch.Closed) : Hot.Route (validator z) := by
  refine ⟨(machine z proof).1,?_⟩
  intro e t tr n ok hot fit ran b
  rw [(machine z proof).2 ok ran n hot,Joint.Station.tasks,Hot.lowerTo fit]

theorem optimum {e : Hot.Caller} {m : Nat} (hot : Hot.Eligible e (fun _ => m)) :
    Slope (Hot.Witness (validator z) e) (Hot.Rival e) (16*(m+1)+1) 2 38 0 :=
  Hot.optimum (charge z mismatch.unsat) hot

end Accelerando.Utf8.Switch
